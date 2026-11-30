//! Parent pools on a Pools contract (`STEPS.md`, sections 8 and 10), and
//! the pools that the parts of an instance name (section 7.2).

use std::collections::BTreeMap;

use alloy::eips::BlockId;
use alloy::primitives::{Address, B256, U256};
use alloy::sol_types::SolEvent;
use anyhow::{Result, anyhow};

use crate::abi::{IBundleJudgeV3, IPools, Part, Pool};
use crate::chain::{Chain, Head};
use crate::instance::Range;

/// A parent pool of an instance, as [`parent_pools`] reads it at one block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParentPool {
    pub pools: Address,
    pub id: U256,
    pub pool: Pool,
    /// Whether its forward window is open at the time of that block.
    pub open: bool,
    /// The instance's `forwardBalance(pools, id)` at that block: all the
    /// tokens of the forward fund of this pool.
    pub balance: U256,
}

/// Whether a pool's forward window is open at `now`: its outcome is `None`,
/// and `now` is at or after its `lock` and before its `ruleBy`.
pub fn window_open(pool: &Pool, now: u64) -> bool {
    pool.outcome == 0 && pool.lock <= now && now < pool.ruleBy
}

/// Whether a pool is a parent pool of the instance at `instance` with the
/// content `content`.
pub fn is_parent(pool: &Pool, instance: Address, content: B256) -> bool {
    pool.judge == instance && pool.content == content
}

/// The parent pools of an instance on the Pools contract at `pools`, from
/// its `PoolOpened` logs in `range`. Each pool is read again with
/// `pool(id)`, and its forward fund with the instance's
/// `forwardBalance(pools, id)`, both at the block `head`. Its forward window
/// is open or closed at the time of `head`.
pub async fn parent_pools(
    chain: &Chain,
    pools: Address,
    instance: Address,
    content: B256,
    range: Range,
    head: Head,
) -> Result<Vec<ParentPool>> {
    let block = BlockId::number(head.number);
    let logs = chain.logs(pools, IPools::PoolOpened::SIGNATURE_HASH, None, range.from, range.to, range.window).await?;
    let mut out = Vec::new();
    for l in &logs {
        let e = IPools::PoolOpened::decode_log_data(l.data())
            .map_err(|e| anyhow!("a PoolOpened log does not decode: {e}"))?;
        if e.judge != instance || e.content != content {
            continue;
        }
        let pool = chain.view_at(pools, IPools::poolCall { id: e.id }, block).await?;
        if is_parent(&pool, instance, content) {
            let balance =
                chain.view_at(instance, IBundleJudgeV3::forwardBalanceCall { pools, id: e.id }, block).await?;
            out.push(ParentPool { pools, id: e.id, open: window_open(&pool, head.timestamp), pool, balance });
        }
    }
    Ok(out)
}

/// What a read of the pool that a part names gives, at one block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartPool {
    /// The part's `pools` is 0: it names no Pools contract, so no pool is
    /// read.
    NoContract,
    /// The pool, as `pool(id)` gives it. Its `judge` is 0 when the id is not
    /// opened yet. In a box, because a `Pool` is much larger than the other
    /// variants.
    Read(Box<Pool>),
    /// The read failed, with this error.
    Unread(String),
}

/// Reads, at the block `block`, the pool that each part names. It makes one
/// `pool(id)` call for each different pair `(pools, id)`, in the order of
/// the parts, so the number of reads is at most the number of parts. The
/// answer has one entry for each part, in order. A read that fails is kept
/// as its error and does not stop the other reads: the caller only shows
/// the pools.
pub async fn part_pools(chain: &Chain, parts: &[Part], block: BlockId) -> Vec<PartPool> {
    let mut read: BTreeMap<(Address, U256), PartPool> = BTreeMap::new();
    let mut out = Vec::with_capacity(parts.len());
    for p in parts {
        if p.pools == Address::ZERO {
            out.push(PartPool::NoContract);
            continue;
        }
        let pair = (p.pools, p.id);
        if let Some(got) = read.get(&pair) {
            out.push(got.clone());
            continue;
        }
        let got = match chain.view_at(p.pools, IPools::poolCall { id: p.id }, block).await {
            Ok(pool) => PartPool::Read(Box::new(pool)),
            Err(e) => PartPool::Unread(format!("{e:#}")),
        };
        out.push(got.clone());
        read.insert(pair, got);
    }
    out
}

/// Whether a pool that `pool(id)` gave is opened: its `judge` is not the
/// zero address.
pub fn is_opened(pool: &Pool) -> bool {
    pool.judge != Address::ZERO
}

/// The words that follow the lines of [`part_pool_lines`] when the pool of
/// a part is not opened, its `judge` is the instance, or its `content` is
/// not the part's `claim`.
pub const WHO_DECIDES: &str = "The judge of the pool of a part decides that part: only that judge can call rule on the pool. \
A pool id whose judge is the zero address is not opened yet. \
When that id is opened, pool(id) returns its judge and content, and its PoolOpened event records them. \
Until then, nothing shows which judge will decide that part.";

/// The lines that show the pool of each part of `parts` (from index 0),
/// with `pools` from [`part_pools`]: whether the pool is opened, its judge,
/// and whether its `content` equals the part's `claim`. A pool whose
/// `judge` is `instance` ends the run with the cause `SelfPart` (STEPS.md
/// section 7.2, item 3), whatever its `content`. When the pool of a part
/// is not opened, its `judge` is `instance`, or its `content` differs, the
/// last line is [`WHO_DECIDES`]. `instance` is the instance that reads the
/// parts.
pub fn part_pool_lines(parts: &[Part], pools: &[PartPool], instance: Address) -> Vec<String> {
    let mut lines = Vec::with_capacity(parts.len() + 1);
    let mut warn = false;
    for (i, (p, got)) in parts.iter().zip(pools).enumerate() {
        let at = format!("part {i}: pool {} on {}", p.id, p.pools);
        lines.push(match got {
            PartPool::NoContract => format!("part {i}: pools is the zero address, so the part names no pool; readParts reverts NotDecided() at this part"),
            PartPool::Unread(e) => format!("{at}: not read ({e})"),
            PartPool::Read(pool) if !is_opened(pool) => {
                warn = true;
                format!("{at}: not opened (its judge is the zero address); readParts reverts NotDecided() at this part until the pool is opened")
            }
            // The judge is checked before the content, in the order of
            // STEPS.md section 7.2, item 3.
            PartPool::Read(pool) if pool.judge == instance => {
                warn = true;
                format!("{at}: opened, judge {} (this instance); readParts ends the run with the cause SelfPart at this part", pool.judge)
            }
            PartPool::Read(pool) => {
                let judge = pool.judge;
                if pool.content == p.claim {
                    format!("{at}: opened, judge {judge}, its content equals the part's claim")
                } else {
                    warn = true;
                    format!(
                        "{at}: opened, judge {judge}, its content {:#x} is not the part's claim {:#x}; readParts ends the run with the cause NotThisClaim at this part",
                        pool.content, p.claim
                    )
                }
            }
        });
    }
    if warn {
        lines.push(WHO_DECIDES.to_string());
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn full(judge: Address, content: B256, outcome: u8, lock: u64, rule_by: u64) -> Pool {
        Pool {
            judge,
            lock,
            outcome,
            yesOnly: Address::ZERO,
            ruleBy: rule_by,
            noOnly: Address::ZERO,
            yes: 0,
            no: 0,
            judgeFee: 0,
            stakeMin: 0,
            remaining: 0,
            basis: 0,
            space: B256::ZERO,
            rules: B256::ZERO,
            content,
        }
    }

    fn pool(outcome: u8, lock: u64, rule_by: u64) -> Pool {
        full(Address::ZERO, B256::ZERO, outcome, lock, rule_by)
    }

    #[test]
    fn windows() {
        assert!(!window_open(&pool(0, 10, 20), 9));
        assert!(window_open(&pool(0, 10, 20), 10));
        assert!(window_open(&pool(0, 10, 20), 19));
        assert!(!window_open(&pool(0, 10, 20), 20));
        assert!(!window_open(&pool(1, 10, 20), 15));
    }

    #[test]
    fn parents() {
        let me = Address::repeat_byte(1);
        let c = B256::repeat_byte(2);
        let p = full(me, c, 0, 0, 0);
        assert!(is_parent(&p, me, c));
        assert!(!is_parent(&p, Address::repeat_byte(3), c));
        assert!(!is_parent(&p, me, B256::ZERO));
    }

    // ------------------------------------------------------------------
    // The pools that parts name, against a stand-in node.

    const POOLS: Address = Address::repeat_byte(0x9a);
    const INSTANCE: Address = Address::repeat_byte(0x1a);
    const JUDGE: Address = Address::repeat_byte(0x33);

    fn part_on(pools: Address, id: u64, claim: B256) -> Part {
        Part { pools, id: U256::from(id), claim, kind: B256::repeat_byte(1), qualifier: B256::ZERO }
    }

    /// A stand-in node with one Pools contract at `POOLS`: id 1 is not
    /// opened, id 2 has the content `0xc1…`, and every other id has the
    /// content `0xc3…`, both with the judge `JUDGE`. A call to any other
    /// address answers with no data, as a node does for an address with no
    /// code.
    fn pools_node() -> crate::mock::Node {
        use alloy::sol_types::{SolCall, SolValue};
        crate::mock::Node::start(|method, params| match method {
            "eth_chainId" => Ok(crate::mock::quantity(1)),
            "eth_call" => {
                let (to, input) = crate::mock::call_of(params);
                if to != Some(POOLS) || input.get(..4) != Some(&IPools::poolCall::SELECTOR[..]) {
                    return Ok(crate::mock::hex(&[]));
                }
                let id = U256::from_be_slice(&input[4..36]);
                let p = if id == U256::from(1u8) {
                    full(Address::ZERO, B256::ZERO, 0, 0, 0)
                } else if id == U256::from(2u8) {
                    full(JUDGE, B256::repeat_byte(0xc1), 0, 10, 20)
                } else {
                    full(JUDGE, B256::repeat_byte(0xc3), 0, 10, 20)
                };
                Ok(crate::mock::hex(&p.abi_encode()))
            }
            m => Err(crate::mock::no_method(m)),
        })
    }

    fn read_pools(node: &crate::mock::Node, parts: &[Part]) -> Vec<PartPool> {
        crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            Ok(part_pools(&chain, parts, BlockId::number(5)).await)
        })
        .unwrap()
    }

    #[test]
    fn the_pool_of_each_part_is_shown() {
        let node = pools_node();
        let parts = vec![
            // Not opened.
            part_on(POOLS, 1, B256::repeat_byte(0xc1)),
            // Opened, with another content.
            part_on(POOLS, 2, B256::repeat_byte(0xc2)),
            // Opened, with the part's claim as its content, two times.
            part_on(POOLS, 3, B256::repeat_byte(0xc3)),
            part_on(POOLS, 3, B256::repeat_byte(0xc3)),
            // No Pools contract.
            part_on(Address::ZERO, 0, B256::ZERO),
            // An address with no code: the read fails.
            part_on(Address::repeat_byte(0x77), 1, B256::ZERO),
        ];
        let got = read_pools(&node, &parts);
        assert_eq!(got.len(), parts.len());
        assert!(matches!(&got[0], PartPool::Read(p) if !is_opened(p)), "{:?}", got[0]);
        assert!(matches!(&got[2], PartPool::Read(p) if is_opened(p) && p.judge == JUDGE), "{:?}", got[2]);
        assert_eq!(got[2], got[3]);
        assert_eq!(got[4], PartPool::NoContract);
        assert!(matches!(&got[5], PartPool::Unread(_)), "{:?}", got[5]);
        // One read for each different pair (pools, id), and none for a part
        // whose pools is 0.
        let calls = node.methods().iter().filter(|m| m.as_str() == "eth_call").count();
        assert_eq!(calls, 4);

        let lines = part_pool_lines(&parts, &got, INSTANCE);
        assert_eq!(lines.len(), parts.len() + 1, "{lines:#?}");
        assert!(lines[0].starts_with(&format!("part 0: pool 1 on {POOLS}")), "{}", lines[0]);
        assert!(lines[0].contains("not opened") && lines[0].contains("NotDecided"), "{}", lines[0]);
        assert!(lines[1].contains(&format!("judge {JUDGE}")), "{}", lines[1]);
        assert!(lines[1].contains("is not the part's claim") && lines[1].contains("NotThisClaim"), "{}", lines[1]);
        assert!(
            lines[2].contains(&format!("opened, judge {JUDGE}, its content equals the part's claim")),
            "{}",
            lines[2]
        );
        assert!(lines[3].starts_with("part 3:") && lines[3].contains("equals the part's claim"), "{}", lines[3]);
        assert!(lines[4].contains("names no pool"), "{}", lines[4]);
        assert!(lines[5].contains("not read"), "{}", lines[5]);
        assert_eq!(lines[6], WHO_DECIDES);
        assert!(
            WHO_DECIDES.contains("decides that part")
                && WHO_DECIDES.contains("A pool id whose judge is the zero address is not opened yet")
                && WHO_DECIDES.contains("Until then, nothing shows which judge will decide that part.")
        );
    }

    #[test]
    fn pools_that_match_get_no_warning() {
        let node = pools_node();
        let parts = vec![part_on(POOLS, 3, B256::repeat_byte(0xc3)), part_on(POOLS, 4, B256::repeat_byte(0xc3))];
        let got = read_pools(&node, &parts);
        let lines = part_pool_lines(&parts, &got, INSTANCE);
        assert_eq!(lines.len(), 2, "{lines:#?}");
        assert!(lines.iter().all(|l| l.contains("equals the part's claim")), "{lines:#?}");
        assert!(!lines.iter().any(|l| l == WHO_DECIDES));
        // A pool whose judge is the instance itself is marked, and the read
        // ends the run there with the cause SelfPart, whatever its content.
        let own = [PartPool::Read(Box::new(full(INSTANCE, B256::repeat_byte(0xc3), 0, 0, 0)))];
        let lines = part_pool_lines(&parts[..1], &own, INSTANCE);
        assert_eq!(lines.len(), 2, "{lines:#?}");
        assert!(lines[0].contains(&format!("judge {INSTANCE} (this instance)")), "{}", lines[0]);
        assert!(lines[0].contains("SelfPart") && !lines[0].contains("equals the part's claim"), "{}", lines[0]);
        assert_eq!(lines[1], WHO_DECIDES);
    }

    // ------------------------------------------------------------------
    // The parent pools of a Final instance, against a stand-in node.

    const CONTENT: B256 = B256::repeat_byte(0xcc);
    const HEAD: Head = Head { number: 100, timestamp: 15, gas_limit: 30_000_000 };

    /// A `PoolOpened` log of the pool `id` on `POOLS`, with the judge
    /// `judge` and the content `CONTENT`, as `eth_getLogs` answers it.
    fn opened(id: u64, judge: Address, index: u64) -> serde_json::Value {
        let data = IPools::PoolOpened {
            id: U256::from(id),
            space: B256::ZERO,
            opener: Address::ZERO,
            rules: B256::ZERO,
            content: CONTENT,
            judge,
            lock: 10,
            ruleBy: 20,
            judgeFee: 0,
            stakeMin: 0,
            yesOnly: Address::ZERO,
            noOnly: Address::ZERO,
            termsHash: B256::ZERO,
        }
        .encode_log_data();
        let log = alloy::rpc::types::Log {
            inner: alloy::primitives::Log { address: POOLS, data },
            block_hash: Some(B256::repeat_byte(0xbb)),
            block_number: Some(1),
            block_timestamp: None,
            transaction_hash: Some(B256::repeat_byte(0xee)),
            transaction_index: Some(0),
            log_index: Some(index),
            removed: false,
        };
        serde_json::to_value(&log).unwrap()
    }

    /// A stand-in node whose latest block is `HEAD`, with the logs of two
    /// opened pools on `POOLS`: id 5, whose judge is `INSTANCE`, and id 6,
    /// whose judge is `JUDGE`. At the block `HEAD`, pool 5 has no outcome,
    /// and the forward fund of the instance for it holds 900. At any other
    /// block (`latest` included), pool 5 has the outcome Yes and that fund
    /// holds 1, so a read at another block gives another window and another
    /// payment.
    fn final_node() -> crate::mock::Node {
        use alloy::sol_types::{SolCall, SolValue};
        crate::mock::Node::start(|method, params| {
            let head = format!("{:#x}", HEAD.number);
            let at_head = crate::mock::block_of(params) == Some(head.as_str());
            match method {
                "eth_chainId" => Ok(crate::mock::quantity(1)),
                "eth_getBlockByNumber" => Ok(crate::mock::block(HEAD)),
                "eth_getLogs" => Ok(serde_json::Value::Array(vec![opened(5, INSTANCE, 0), opened(6, JUDGE, 1)])),
                "eth_call" => {
                    let (to, input) = crate::mock::call_of(params);
                    let selector = input.get(..4);
                    if to == Some(POOLS) && selector == Some(&IPools::poolCall::SELECTOR[..]) {
                        let outcome = if at_head { 0 } else { 1 };
                        return Ok(crate::mock::hex(&full(INSTANCE, CONTENT, outcome, 10, 20).abi_encode()));
                    }
                    if to == Some(INSTANCE) && selector == Some(&IBundleJudgeV3::forwardBalanceCall::SELECTOR[..]) {
                        let balance = U256::from(if at_head { 900u64 } else { 1u64 });
                        return Ok(crate::mock::hex(&balance.abi_encode()));
                    }
                    Ok(crate::mock::hex(&[]))
                }
                m => Err(crate::mock::no_method(m)),
            }
        })
    }

    #[test]
    fn the_parent_pools_are_read_at_the_head_block() {
        let node = final_node();
        let found = crate::chain::block_on(async {
            let chain = crate::chain::connect(&node.url).await?;
            parent_pools(&chain, POOLS, INSTANCE, CONTENT, Range { from: 0, to: HEAD.number, window: None }, HEAD).await
        })
        .unwrap();
        // Pool 6 has another judge, so only pool 5 is a parent pool.
        assert_eq!(found.len(), 1, "{found:?}");
        let p = &found[0];
        assert_eq!((p.pools, p.id), (POOLS, U256::from(5u8)));
        // The pool and its forward fund as they are at the block HEAD, and
        // the window at the time of HEAD.
        assert_eq!(p.pool.outcome, 0);
        assert!(p.open);
        assert_eq!(p.balance, U256::from(900u64));
        // Two reads, pool(5) and forwardBalance, both at the block HEAD.
        let blocks = node.blocks();
        assert_eq!(blocks.len(), 2, "{blocks:?}");
        let want = format!("{:#x}", HEAD.number);
        assert!(blocks.iter().all(|(_, b)| b.as_deref() == Some(want.as_str())), "{blocks:?}");
    }
}
