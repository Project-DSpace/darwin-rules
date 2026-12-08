//! Forms from files and from a form store on a chain.
//!
//! A form is read from BendTT files (`.bendtt`, read as one book in the
//! order given, with an entry name), or from a form file that `rules
//! encode` writes: a JSON object with the entry's key and the list of
//! groups, each with its bytes in hex.

use std::path::{Path, PathBuf};

use alloy::eips::BlockId;
use alloy::primitives::{Address, B256, Bytes};
use alloy::sol_types::SolCall;
use anyhow::{Context, Result, anyhow, bail};
use form::{Form, Group, Key, Order, Stored};
use serde_json::{Value, json};

use crate::abi::IFormStore;
use crate::chain::Chain;
use crate::tx::{self, Outcome, Sending};

/// The groups of a form, decoded, in the order of the form, and the key
/// of its entry.
#[derive(Clone, Debug)]
pub struct Loaded {
    pub groups: Vec<Group>,
    pub entry: Key,
    /// The names of each group's members, when the form came from a book.
    pub names: Vec<Vec<String>>,
}

/// The name of an order, as a form file writes it.
pub fn order_name(o: Order) -> &'static str {
    match o {
        Order::Canonical => "canonical",
        Order::Tied => "tied",
        Order::Cycle => "cycle",
    }
}

/// A form as the JSON of a form file.
pub fn form_json(f: &Form) -> Value {
    json!({
        "entry": format!("0x{}", form::hex(&f.entry)),
        "groups": f.groups.iter().map(|g| json!({
            "bytes": format!("0x{}", form::hex(&g.bytes)),
            "hash": format!("0x{}", form::hex(&g.hash)),
            "keys": g.keys.iter().map(|k| format!("0x{}", form::hex(k))).collect::<Vec<_>>(),
            "names": g.names,
            "order": order_name(g.order),
            "opaque": g.opaque,
        })).collect::<Vec<_>>(),
    })
}

/// Reads BendTT files as one book: their texts joined with a line end.
pub fn read_book(paths: &[PathBuf]) -> Result<Vec<u8>> {
    let mut text = Vec::new();
    for (i, p) in paths.iter().enumerate() {
        if i > 0 {
            text.push(b'\n');
        }
        text.extend_from_slice(&std::fs::read(p).with_context(|| format!("reading {}", p.display()))?);
    }
    Ok(text)
}

fn is_book(p: &Path) -> bool {
    p.extension().is_some_and(|e| e == "bendtt")
}

/// Encodes the entry `entry` of the BendTT files `paths`.
pub fn encode_books(paths: &[PathBuf], entry: &str) -> Result<Form> {
    let text = read_book(paths)?;
    form::encode_text(&text, entry).map_err(|e| anyhow!("{e}"))
}

/// Reads a form: from BendTT files with `entry`, or from one form file.
pub fn read_form(paths: &[PathBuf], entry: Option<&str>) -> Result<Loaded> {
    if paths.is_empty() {
        bail!("give a form: BendTT files with --entry, or a form file");
    }
    if paths.iter().all(|p| is_book(p.as_path())) {
        let entry = entry.ok_or_else(|| anyhow!("BendTT files require --entry"))?;
        let f = encode_books(paths, entry)?;
        let mut groups = Vec::new();
        for g in &f.groups {
            groups.push(
                form::decode(&g.bytes).map_err(|e| anyhow!("the encoder wrote a group that does not decode: {e}"))?,
            );
        }
        return Ok(Loaded { groups, entry: f.entry, names: f.groups.iter().map(|g| g.names.clone()).collect() });
    }
    if paths.len() != 1 {
        bail!("give one form file, or BendTT files only");
    }
    if entry.is_some() {
        bail!("--entry is for BendTT files; a form file names its entry");
    }
    read_form_file(&paths[0])
}

/// Reads a form file.
pub fn read_form_file(path: &Path) -> Result<Loaded> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let v: Value = serde_json::from_str(&text).with_context(|| format!("{} is not JSON", path.display()))?;
    let entry =
        key_of_text(v.get("entry").and_then(Value::as_str).ok_or_else(|| anyhow!("the form file has no entry"))?)?;
    let list =
        v.get("groups").and_then(Value::as_array).ok_or_else(|| anyhow!("the form file has no list of groups"))?;
    let mut groups = Vec::new();
    let mut names = Vec::new();
    for (i, g) in list.iter().enumerate() {
        let hex = g.get("bytes").and_then(Value::as_str).ok_or_else(|| anyhow!("group {i} has no bytes"))?;
        let bytes = form::unhex(hex).ok_or_else(|| anyhow!("the bytes of group {i} are not hex"))?;
        groups.push(form::decode(&bytes).map_err(|e| anyhow!("group {i} does not decode: {e}"))?);
        let n: Vec<String> = g
            .get("names")
            .and_then(Value::as_array)
            .map(|a| a.iter().filter_map(|s| s.as_str().map(str::to_string)).collect())
            .unwrap_or_default();
        names.push(n);
    }
    Ok(Loaded { groups, entry, names })
}

/// A key from `0x` and 64 hex digits.
pub fn key_of_text(s: &str) -> Result<Key> {
    Ok(crate::config::parse_b256(s)?.0)
}

/// The stored groups that `key` needs, read from the form store at
/// `store`: the group of `key`, and again and again every group that a read
/// group names. Each group is read from its code (from byte 1), and the key
/// at the position that `codeOf` gives is checked against the key asked
/// for. Then the groups go through the store's checks in storing order
/// ([`store_checked`]), so a group that the checks refuse is an error. Every
/// read is at the block `block`.
pub async fn load_stored(chain: &Chain, store: Address, key: Key, block: BlockId) -> Result<Stored> {
    let mut read = Stored::new();
    let mut todo = vec![key];
    while let Some(k) = todo.pop() {
        if read.contains(&k) {
            continue;
        }
        let g = read_stored_group(chain, store, k, block).await?;
        for named in g.named_keys() {
            if !read.contains(&named) {
                todo.push(named);
            }
        }
        read.add(g);
    }
    store_checked(read.groups())
}

/// Runs the store's checks (FORMAT.md section 12.1) on `groups` in storing
/// order, each with the groups before it as the stored keys, and returns the
/// set. A group that the checks refuse is an error: a store that makes the
/// checks does not hold it.
pub fn store_checked(groups: &[Group]) -> Result<Stored> {
    let mut stored = Stored::new();
    for g in storing_order(groups) {
        stored.store(g.bytes()).map_err(|e| {
            anyhow!("the group with the key 0x{} does not pass the store's checks: {e}", form::hex(&g.key(0)))
        })?;
    }
    Ok(stored)
}

/// The group of `key` in the form store at `store`, with `codeOf` and the
/// code both read at the block `block`.
pub async fn read_stored_group(chain: &Chain, store: Address, key: Key, block: BlockId) -> Result<Group> {
    let at = chain.view_at(store, IFormStore::codeOfCall { key: B256::from(key) }, block).await?;
    if at.code == Address::ZERO {
        bail!("the form store does not hold the key 0x{}", form::hex(&key));
    }
    let code = chain.code_at(at.code, block).await?;
    if code.first() != Some(&0x00) {
        bail!("the code at {} does not start with the byte 0x00 of a stored group", at.code);
    }
    let g = form::decode(&code[1..]).map_err(|e| anyhow!("the group at {} does not decode: {e}", at.code))?;
    if u64::from(at.position) >= g.members().len() as u64 || g.key(at.position) != key {
        bail!("the group at {} does not have the key 0x{} at position {}", at.code, form::hex(&key), at.position);
    }
    Ok(g)
}

/// Stores group `i` of a form, `g`, at the form store `store`: simulates
/// `store(group)`, and, with `--send`, sends it. The keys that the
/// simulation returns must be the keys that this tool computes (FORMAT.md,
/// section 9) before anything is sent ([`check_store_keys`]), in a dry run
/// and with `--send` alike. When the simulation reverts with no revert
/// data, the error also gives the lengths that a chain's caps apply to
/// ([`no_revert_data_note`]), compared with `code_cap` (`--code-cap`) when
/// it is given.
pub async fn store_group(
    chain: &Chain,
    sending: &Sending,
    store: Address,
    i: usize,
    g: &Group,
    code_cap: Option<u64>,
) -> Result<Outcome> {
    let data: Bytes = IFormStore::storeCall { group: Bytes::copy_from_slice(g.bytes()) }.abi_encode().into();
    let want: Vec<B256> = g.keys().into_iter().map(B256::from).collect();
    let length = g.bytes().len();
    tx::run_explained(
        chain,
        sending,
        store,
        data,
        None,
        |returned| check_store_keys(store, i, &want, returned),
        |revert| revert.is_empty().then(|| no_revert_data_note(i, length, code_cap)),
    )
    .await
}

/// The words added to the error of a simulation of `store(group)` that
/// reverts with no revert data, for group `i` of `length` bytes. The store
/// keeps a group as code of the group's length plus 1 byte (the byte 0x00,
/// then the group), and makes that code with creation code of the group's
/// length plus 15 bytes (FORMAT.md, sections 12.3 and 12.4). A chain refuses creation
/// code above its own cap on creation code, and code above its own cap on
/// code; a call that runs out of gas also ends with no revert data. With
/// `code_cap`, the words state whether the code is above it. The tool has no
/// cap of its own.
pub fn no_revert_data_note(i: usize, length: usize, code_cap: Option<u64>) -> String {
    let length = u64::try_from(length).unwrap_or(u64::MAX);
    let code = length.saturating_add(1);
    let creation = length.saturating_add(15);
    let mut s = format!(
        "Group {i} is {length} bytes: its stored code is {code} bytes (the group plus 1) and its creation code is {creation} bytes (the group plus 15). \
A chain refuses creation code that is larger than its cap on creation code, and code that is larger than its cap on code. \
A call that runs out of gas also gives no revert data"
    );
    match code_cap {
        Some(cap) if code > cap => s.push_str(&format!(
            ". The stored code, {code} bytes, is larger than the cap of {} that --code-cap gives: the group exceeds that cap on code",
            crate::counted(cap, "byte", "bytes")
        )),
        Some(cap) => s.push_str(&format!(
            ". The stored code, {code} bytes, is not larger than the cap of {} that --code-cap gives: the group does not exceed that cap on code, so the cause is the chain's cap on creation code or the gas",
            crate::counted(cap, "byte", "bytes")
        )),
        None => s.push_str(". Give --code-cap with the chain's cap on code to compare the stored code with it"),
    }
    s
}

/// An error when `returned`, the data that a simulation of `store(group)`
/// at `store` returns for group `i`, is not the list of keys `want`.
pub fn check_store_keys(store: Address, i: usize, want: &[B256], returned: &[u8]) -> Result<()> {
    let keys = IFormStore::storeCall::abi_decode_returns(returned).map_err(|e| {
        anyhow!(
            "the simulation of store at {store} returns 0x{} for group {i}, which is not a list of keys ({e}): nothing is sent",
            form::hex(returned)
        )
    })?;
    if keys != want {
        let list = |k: &[B256]| k.iter().map(|w| format!("{w:#x}")).collect::<Vec<_>>().join(", ");
        bail!(
            "the simulation of store at {store} returns the keys [{}] for group {i}, and this tool computes [{}]: the store gives other keys than FORMAT.md section 9, so nothing is sent",
            list(&keys),
            list(want)
        );
    }
    Ok(())
}

/// The groups of a stored set in an order where each group comes after the
/// groups that it names, as the type check of a form requires.
pub fn in_storing_order(stored: &Stored) -> Vec<Group> {
    storing_order(stored.groups())
}

/// `groups` in an order where each group comes after the groups that it
/// names. Groups that name a key that no earlier group has come last, in
/// their order.
pub fn storing_order(groups: &[Group]) -> Vec<Group> {
    let mut placed = vec![false; groups.len()];
    let mut out: Vec<Group> = Vec::with_capacity(groups.len());
    let mut have = Stored::new();
    while out.len() < groups.len() {
        let mut moved = false;
        for (i, g) in groups.iter().enumerate() {
            if !placed[i] && g.named_keys().iter().all(|k| have.contains(k)) {
                placed[i] = true;
                have.add(g.clone());
                out.push(g.clone());
                moved = true;
            }
        }
        if !moved {
            // A stored set has no cycle between groups. Keep the rest as
            // they are, so the check reports the missing key.
            for (i, g) in groups.iter().enumerate() {
                if !placed[i] {
                    out.push(g.clone());
                }
            }
            break;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK: &str = "Color : *(.Q2) =\n  Σx0 : <Red, Green, Blue> -> <()>\n\nPick : Color =\n  (.Red, ())\n";

    #[test]
    fn a_form_file_round_trips() {
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let dir = std::env::temp_dir().join(format!("rules-form-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("form.json");
        std::fs::write(&path, form_json(&f).to_string()).unwrap();
        let back = read_form(std::slice::from_ref(&path), None).unwrap();
        assert_eq!(back.entry, f.entry);
        assert_eq!(back.groups.len(), f.groups.len());
        for (a, b) in back.groups.iter().zip(&f.groups) {
            assert_eq!(a.bytes(), b.bytes.as_slice());
        }
        assert!(read_form(&[path], Some("Pick")).is_err());
        let book = dir.join("book.bendtt");
        std::fs::write(&book, BOOK).unwrap();
        let from_book = read_form(std::slice::from_ref(&book), Some("Pick")).unwrap();
        assert_eq!(from_book.entry, f.entry);
        assert!(read_form(&[book], None).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn stored_groups_go_through_the_checks() {
        // Read from a store in any order, the groups are checked in storing
        // order.
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let groups: Vec<Group> = f.groups.iter().rev().map(|g| form::decode(&g.bytes).unwrap()).collect();
        let stored = store_checked(&groups).unwrap();
        assert!(stored.contains(&f.entry));
        // A group that decodes but that the checks refuse: one member whose
        // body is `Var 0` (FORMAT.md section 15, "not closed").
        let open = form::unhex("0x010000000100000000150000001a0d00000002513204000000070000000000").unwrap();
        let bad = form::decode(&open).unwrap();
        let mut with_bad = groups.clone();
        with_bad.push(bad);
        let e = store_checked(&with_bad).unwrap_err().to_string();
        assert!(e.contains("does not pass the store's checks"), "{e}");
        assert!(e.contains("not closed"), "{e}");
        // A group that names a key that no group has.
        let user = groups.iter().find(|g| !g.named_keys().is_empty()).expect("Pick names Color").clone();
        let e = store_checked(&[user]).unwrap_err().to_string();
        assert!(e.contains("does not pass the store's checks"), "{e}");
    }

    /// A stand-in node whose form store answers `store(group)` with `keys`,
    /// and every estimate with 50,000 gas. Other methods (the nonce, the
    /// gas price, a send) have no answer.
    fn store_node(keys: Vec<B256>) -> crate::mock::Node {
        use alloy::sol_types::SolValue;
        crate::mock::Node::start(move |method, _params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_call" => Ok(crate::mock::hex(&keys.abi_encode())),
            "eth_estimateGas" => Ok(crate::mock::quantity(50_000)),
            m => Err(crate::mock::no_method(m)),
        })
    }

    fn sending(send: bool) -> Sending {
        let key = alloy::signers::local::PrivateKeySigner::from_slice(&[0x11; 32]).unwrap();
        Sending { send, key: Some(key), ..Sending::default() }
    }

    fn store_with(node: &crate::mock::Node, s: &Sending, g: &Group) -> Result<Outcome> {
        store_capped(node, s, g, None)
    }

    fn store_capped(node: &crate::mock::Node, s: &Sending, g: &Group, code_cap: Option<u64>) -> Result<Outcome> {
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            store_group(&chain, s, Address::repeat_byte(0x5a), 0, g, code_cap).await
        })
    }

    /// A stand-in node whose form store fails every call: with no revert
    /// data, as a node answers a call that runs out of gas, or, with `data`,
    /// as a revert with that data.
    fn failing_node(data: Option<Vec<u8>>) -> crate::mock::Node {
        crate::mock::Node::start(move |method, _params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_call" => match &data {
                None => Err((-32000, "out of gas".to_string(), None)),
                Some(d) => Err((3, "execution reverted".to_string(), Some(format!("0x{}", form::hex(d))))),
            },
            m => Err(crate::mock::no_method(m)),
        })
    }

    #[test]
    fn a_store_with_no_revert_data_gives_the_lengths() {
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let g = form::decode(&f.groups[0].bytes).unwrap();
        let length = g.bytes().len() as u64;
        let (code, creation) = (length + 1, length + 15);
        // Without --code-cap: the lengths, and the two caps of a chain.
        let node = failing_node(None);
        let e = store_with(&node, &sending(true), &g).unwrap_err().to_string();
        assert!(e.contains("no revert data"), "{e}");
        assert!(e.contains(&format!("Group 0 is {length} bytes")), "{e}");
        assert!(e.contains(&format!("its stored code is {code} bytes")), "{e}");
        assert!(e.contains(&format!("its creation code is {creation} bytes")), "{e}");
        assert!(e.contains("cap on creation code") && e.contains("cap on code"), "{e}");
        assert!(e.contains("Give --code-cap"), "{e}");
        // Nothing is estimated or sent after the simulation.
        let m = node.methods();
        for never in ["eth_estimateGas", "eth_getTransactionCount", "eth_sendRawTransaction"] {
            assert!(!m.contains(&never.to_string()), "{never} in {m:?}");
        }
        // With --code-cap below the stored code: the group exceeds it.
        let node = failing_node(None);
        let e = store_capped(&node, &sending(false), &g, Some(code - 1)).unwrap_err().to_string();
        assert!(e.contains(&format!("is larger than the cap of {} bytes that --code-cap gives", code - 1)), "{e}");
        assert!(e.contains("the group exceeds that cap on code"), "{e}");
        // With --code-cap at the stored code: the group does not exceed it.
        let node = failing_node(None);
        let e = store_capped(&node, &sending(false), &g, Some(code)).unwrap_err().to_string();
        assert!(e.contains(&format!("is not larger than the cap of {code} bytes")), "{e}");
        assert!(e.contains("cap on creation code or the gas"), "{e}");
        // A revert with data names the error, with no lengths.
        use alloy::sol_types::SolError;
        let node = failing_node(Some(crate::abi::IFormStore::NotCreated {}.abi_encode()));
        let e = store_with(&node, &sending(false), &g).unwrap_err().to_string();
        assert!(e.contains("NotCreated"), "{e}");
        assert!(!e.contains("creation code is"), "{e}");
    }

    #[test]
    fn the_note_counts_the_loader_and_the_stop_byte() {
        let s = no_revert_data_note(3, 100, None);
        assert!(s.starts_with("Group 3 is 100 bytes: its stored code is 101 bytes"), "{s}");
        assert!(s.contains("its creation code is 115 bytes"), "{s}");
        // The creation code is the loader and the stored code, as the
        // encoder makes it.
        assert_eq!(form::key::creation_code(&[0u8; 100]).unwrap().len(), 115);
        assert!(no_revert_data_note(0, 100, Some(100)).contains("exceeds that cap on code"));
        assert!(no_revert_data_note(0, 100, Some(101)).contains("does not exceed that cap on code"));
    }

    #[test]
    fn a_store_with_other_keys_gets_nothing_sent() {
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let g = form::decode(&f.groups[0].bytes).unwrap();
        let want: Vec<B256> = g.keys().into_iter().map(B256::from).collect();
        let other = vec![B256::repeat_byte(0xee); want.len()];
        // With --send and a key, the comparison comes before the estimate
        // and before the nonce: nothing is sent.
        let node = store_node(other.clone());
        let e = store_with(&node, &sending(true), &g).unwrap_err().to_string();
        assert!(e.contains("other keys") && e.contains("nothing is sent"), "{e}");
        let m = node.methods();
        assert!(m.contains(&"eth_call".to_string()), "{m:?}");
        for never in ["eth_estimateGas", "eth_getTransactionCount", "eth_sendRawTransaction"] {
            assert!(!m.contains(&never.to_string()), "{never} in {m:?}");
        }
        // A dry run stops the same way.
        let node = store_node(other);
        assert!(store_with(&node, &sending(false), &g).is_err());
        // Data that is not a list of keys stops before a send too.
        let node = crate::mock::Node::start(|method, _| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_call" => Ok(crate::mock::hex(&[1, 2, 3])),
            m => Err(crate::mock::no_method(m)),
        });
        let e = store_with(&node, &sending(true), &g).unwrap_err().to_string();
        assert!(e.contains("not a list of keys"), "{e}");
        assert!(!node.methods().contains(&"eth_sendRawTransaction".to_string()));
    }

    #[test]
    fn a_store_with_the_same_keys_goes_on_to_send() {
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let g = form::decode(&f.groups[0].bytes).unwrap();
        let want: Vec<B256> = g.keys().into_iter().map(B256::from).collect();
        // A dry run: simulated, with the estimate as the gas limit.
        let node = store_node(want.clone());
        match store_with(&node, &sending(false), &g).unwrap() {
            Outcome::Simulated { gas, .. } => assert_eq!(gas, 50_000),
            o => panic!("{o:?}"),
        }
        // With --send: past the comparison, the send reads the nonce, which
        // this stand-in node does not answer.
        let node = store_node(want);
        let e = format!("{:#}", store_with(&node, &sending(true), &g).unwrap_err());
        assert!(e.contains("nonce"), "{e}");
        assert!(node.methods().contains(&"eth_getTransactionCount".to_string()));
    }

    #[test]
    fn storing_order_puts_named_groups_first() {
        let f = form::encode_text(BOOK.as_bytes(), "Pick").unwrap();
        let mut stored = Stored::new();
        for g in f.groups.iter().rev() {
            stored.add(form::decode(&g.bytes).unwrap());
        }
        let order = in_storing_order(&stored);
        let mut have = Stored::new();
        for g in &order {
            assert!(g.named_keys().iter().all(|k| have.contains(k)));
            have.add(g.clone());
        }
    }
}
