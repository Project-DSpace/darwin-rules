// SPDX-License-Identifier: Apache-2.0
pragma solidity >=0.8.30 <0.9.0;

/// @title A store of BendTT definitions, each kept under a key that the store computes
/// @notice Terms used in this file:
///
/// - A **definition** is one entry of a BendTT book: an opaque flag, a type
///   and a body. BendTT is the core language of Bend; its kernel is
///   `bendtt.lean` in Bend 2.0.39.
/// - A **group** is the byte string of one or more definitions that refer to
///   each other in a cycle (one strongly connected component of the
///   reference graph), encoded as `FORMAT.md` specifies. A definition with no
///   cycle is a group of one member. Inside a group, a reference to another
///   member is a position; a reference outside the group is the key of a
///   definition already stored.
/// - A **member** is one definition of a group. Its **position** is its
///   index in the group's order, from 0.
/// - A **key** is the 32-byte name of one member. `FORMAT.md` gives the
///   method: it uses only the bytes of the group and the member's position.
///   So the same definitions give the same keys on every chain and in every
///   tool, whatever the names and order of the book they came from.
///
/// What the store does:
///
/// - `store(group)` decodes the group and checks it. When every check
///   passes, it keeps the group as the runtime code of a new contract, made
///   with CREATE2, salt `keccak256(group)`. That code is the byte 0x00
///   followed by the group's bytes, unchanged. A call to that code stops at
///   its first byte (0x00 is STOP) and does nothing. A reader skips byte 0,
///   for example with EXTCODECOPY from offset 1.
/// - The CREATE2 address depends only on the store's address, the salt and
///   the creation code. `FORMAT.md` section 12.4 gives the creation code
///   byte for byte: a 14-byte loader that holds the length `R` of the
///   runtime code, followed by the runtime code:
///   `0x63 ‖ R:u32 ‖ 0x80 0x60 0x0e 0x60 0x00 0x39 0x60 0x00 0xf3 ‖ 0x00 ‖ group`,
///   where `R` is the length of the group plus 1, as 4 bytes, big-endian.
///   The address is the last 20 bytes of
///   `keccak256(0xff ‖ store ‖ keccak256(group) ‖ keccak256(creation code))`.
///   So anyone can compute, off the chain, the address of a group's code.
/// - The checks are the ones `FORMAT.md` lists, and no others: the store
///   does not run Bend's type check and sets no size limit. The chain's own
///   limits apply: its cap on the size of contract code (on Ethereum, 24,576
///   bytes, EIP-170; other chains set other values) and its gas limit for one
///   transaction. A group whose code is above the chain's cap cannot be
///   stored. The result of the call depends on the length of the group's
///   creation code (the group's length plus 15 bytes) against the chain's
///   cap on the size of creation code (on Ethereum, 49,152 bytes, EIP-3860;
///   other chains set other values):
///   - When the creation code is not above that cap, the creation code
///     runs, the CREATE2 fails because the code it returns is above the cap
///     on code, and `store` reverts with `NotCreated`. The CREATE2 uses all
///     the gas that it gets, which is all but 1/64 of the gas that `store`
///     has at that point.
///   - When the creation code is above that cap, the CREATE2 instruction
///     stops the call of `store` itself, before `store` can revert: the call
///     ends with no revert data and uses all the gas given to it, as when
///     it runs out of gas.
///   A group whose `store` transaction runs out of gas is not stored
///   either. In each case nothing is stored, and no case has a refusal code
///   (`FORMAT.md` section 12.3). So a sender simulates the call (for
///   example with `eth_call`) before it sends a transaction, and a contract
///   that calls `store` forwards to it only gas that the contract can lose.
/// - A group's order is canonical: `FORMAT.md` fixes at most one order of
///   the members of each set of definitions (none for a tied set, which
///   the store refuses), and the store refuses every other order. So each
///   set of definitions that the store accepts has one group, one code
///   address and one key for each member.
/// - A group may refer outside itself only to keys already stored. So the
///   stored keys always form a graph with no cycle between groups, and each
///   group is stored after every group it refers to.
/// - Anyone may store any group that passes the checks, and pays the gas.
///   The store has no owner, setter, pause, upgrade, proxy or delegatecall,
///   and holds no tokens. Its storage holds one entry for each stored key
///   (the address of the group's code and the member's position), written
///   once, when the group is stored, and never changed or removed.
///
/// Refusals `Refused(code, at)`. `FORMAT.md` section 12.1 defines each
/// check and the order in which the checks run; the first check that fails
/// gives the refusal. The code numbers are not that order. The checks run
/// in this order:
///
/// | order | check           | code   | `at`                                                        |
/// |-------|-----------------|--------|-------------------------------------------------------------|
/// | 1     | decode          | 1      | the byte offset in `group` at which decoding failed         |
/// | 2     | opaque          | 5      | the position of the first member that has the opaque flag   |
/// | 3     | unknown key     | 2      | the byte offset in `group` of the first tag 0x01 node (a    |
/// |       |                 |        | reference by key), in offset order, whose key is not stored |
/// | 4     | not closed      | 3      | the position of the first member whose body is not closed   |
/// | 5     | one component   | 6      | the smallest position of a member that is not reachable     |
/// |       |                 |        | from member 0, or from which member 0 is not reachable, in  |
/// |       |                 |        | the group's reference graph                                 |
/// | 6     | canonical order | 6 or 7 | 6 (not canonical) or 7 (tied), with the position `i` at     |
/// |       |                 |        | which the check of `FORMAT.md` section 8.4 fails            |
/// | 7     | not live        | 4      | the position of the first member that fails the live check  |
///
/// So code 6 (not canonical) has two sources: the one-component check
/// (order 5) and the order check (order 6).
///
/// Each code is a check on the group's bytes and on which keys are stored,
/// so the same group, given the same stored keys, gets the same answer from
/// the store and from the off-chain checker.
interface IFormStore {
    /// One for each member of a group, in position order, when the group is
    /// stored for the first time. `code` is the address of the group's code;
    /// `position` is the member's index in the group. A second `store` of the
    /// same group emits nothing.
    event Stored(bytes32 indexed key, address indexed code, uint32 position);

    /// The group fails a check. `code` is a refusal code of the table above,
    /// from 1 to 7; `at` is what the table gives for that code.
    error Refused(uint8 code, uint256 at);
    /// The group passed every check, but the CREATE2 that keeps its code
    /// failed, for example because the code is above the chain's cap on
    /// contract code or because the CREATE2 ran out of gas. Nothing was
    /// stored. A group whose creation code is above the chain's cap on
    /// creation code does not give this error: the call ends with no revert
    /// data.
    error NotCreated();

    /// Stores a group and returns the key of each member.
    ///
    /// - Who may call: anyone.
    /// - Checks: decodes `group` and runs the checks of `FORMAT.md` section
    ///   12.1 in their order (the `order` column of the refusal table); every
    ///   key the group names outside itself must be stored already (`stored`
    ///   is true for it).
    /// - Changes: when the group's code does not exist yet, creates it at its
    ///   CREATE2 address (salt `keccak256(group)`, runtime code
    ///   `0x00 ‖ group`, creation code as `FORMAT.md` section 12.4) and emits one `Stored` for each member, in position
    ///   order. When the code exists already (the same group was stored
    ///   before), it changes nothing and emits nothing.
    /// - Returns: `keys[i]` is the key of the member at position `i`, the
    ///   same keys every time the same group is given, stored or not before.
    /// - Reverts: `Refused(code, at)` when a check fails, `NotCreated` when
    ///   the CREATE2 fails. When the creation code is above the chain's cap
    ///   on creation code, or when the gas runs out, the call ends with no
    ///   revert data. A call that fails stores nothing.
    function store(bytes calldata group) external returns (bytes32[] memory keys);

    /// Whether `key` names a stored member.
    ///
    /// - Who may call: anyone; a view.
    /// - Returns: true exactly when a group with a member of this key was
    ///   stored. A key once stored stays stored for ever: no function removes
    ///   code.
    function stored(bytes32 key) external view returns (bool);

    /// Where the member of `key` is kept.
    ///
    /// - Who may call: anyone; a view.
    /// - Returns: `code`, the address of the group's code (the group's bytes
    ///   from byte 1 of that code), and `position`, the member's index in
    ///   the group. For a key not stored, `(address(0), 0)`; it never
    ///   reverts. A reader of a returned address does not compute the key
    ///   again: the store computed it before it kept the code.
    function codeOf(bytes32 key) external view returns (address code, uint32 position);
}
