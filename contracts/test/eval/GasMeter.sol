// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.38;

import {IFormEvaluator, IFormPartSource} from "../../src/IFormEvaluator.sol";
import {IFormStore} from "../../src/IFormStore.sol";
import {FormEvaluator} from "../../src/FormEvaluator.sol";
import {Slots} from "../../src/eval/Slots.sol";
import {Machine, Runs} from "../../src/eval/Machine.sol";
import {Step, Ctx} from "../../src/eval/Step.sol";
import {Arena} from "../../src/eval/Arena.sol";

/// The evaluator with one more function, `runMetered`, for the gas tests
/// (`Gas.t.sol`). `runMetered` is `run` cut into its parts, each measured
/// with `gasleft()`: it does the steps one at a time with `Step.many(m, c, 1)`
/// and, after a step, the flush in the middle of the call under the
/// condition of `Step` (the arena holds `Arena.LIMIT` bytes or more and the
/// call has steps left), then the flush at the end and `Runs.save`, as `run`
/// does. A call of `Step.many` for one step sets the free memory pointer
/// `Arena.RESERVE` bytes above the arena before the step, checks the arena
/// after it and sets the pointer back to the arena's top, which is what the
/// loop of `Step` does for each step. So the steps, the storage they read,
/// the slots and words the flushes write, and the memory of the arena are
/// those of `run`.
///
/// Two differences, both small: each measure includes the jump into the
/// measured function and the reading of `gasleft()` (some tens of gas), and
/// the record of the measures (`Meter`, 14 words) is in memory below the
/// arena, so the arena starts 448 bytes higher than in `run`. The figures
/// of whole calls in `Gas.t.sol` are taken on a `FormEvaluator`, not here.
///
/// `fill` puts that many bytes of unused memory at the start of the arena
/// before the first step, and pays for that memory, as if earlier steps of
/// the call had made nodes and frames that nothing reaches. No step and no
/// flush reads them: a step reaches only what the state reaches, and the
/// flush starts from the state. So a step measured after a fill of
/// `Arena.LIMIT - 32` bytes (the most the arena can hold when a step starts,
/// since nodes and frames are 128 and 96 bytes) does the work it does with
/// an empty arena, with its memory at the highest place that a step's
/// memory can start.
contract MeteredEvaluator is FormEvaluator {
    struct Meter {
        uint256 done; // the steps done
        uint256 status; // the run's status after the call
        uint256 stepsGas; // the gas of all the steps
        uint256 stepGas; // the gas of the step that used the most
        uint256 stepGrowth; // the most bytes that one step added to the arena
        uint256 midFlushes; // the flushes in the middle of the call
        uint256 midFlushGas; // the gas of the mid-call flush that used the most
        uint256 midFlushFrames; // the frames of the arena at that flush
        uint256 midFlushArena; // the bytes of the arena at that flush
        uint256 endFlushGas; // the gas of the flush at the end of the call
        uint256 endFlushFrames; // the frames of the arena at that flush
        uint256 endArena; // the bytes of the arena at that flush
        uint256 saveGas; // the gas of `Runs.save`
        uint256 fill; // the bytes of the fill
    }

    /// The bytes of the arena's header (`Arena`).
    uint256 internal constant HEADER = 0x20;

    constructor(IFormStore store_) FormEvaluator(store_) {}

    /// `run(runId, maxSteps)` in measured parts, after a fill of `fill`
    /// bytes (a multiple of 32, less than `Arena.LIMIT`). The run must be
    /// Running.
    function runMetered(uint256 runId, uint256 maxSteps, uint256 fill) external returns (Meter memory mt) {
        uint256 base = Slots.runBase(msg.sender, runId);
        if (Runs.statusAt(false, base) != Runs.RUNNING) revert NotSealed(runId);
        Machine memory m = Runs.open(false, base);
        Ctx memory c = Ctx({store: STORE, owner: msg.sender, fromCalldata: false, parts: 0});
        Arena.open(m);
        require(fill % 32 == 0 && fill < Arena.LIMIT, "fill");
        _fill(m.sp, fill);
        mt.fill = fill;
        _steps(m, c, maxSteps, mt);
        if (mt.done != 0) _end(m, mt);
        mt.status = m.status;
    }

    function _fill(uint256 sp, uint256 fill) private pure {
        if (fill == 0) return;
        assembly {
            let t := add(add(sp, HEADER), fill)
            mstore(sp, t)
            mstore(sub(t, 0x20), 0)
            mstore(0x40, t)
        }
    }

    function _steps(Machine memory m, Ctx memory c, uint256 maxSteps, Meter memory mt) private {
        uint256 sp = m.sp;
        uint256 full = Arena.fullAt(sp);
        while (mt.done < maxSteps && m.mode != Runs.DONE) {
            uint256 a0 = Arena.top(sp);
            uint256 g0 = gasleft();
            Step.many(m, c, 1);
            uint256 g = g0 - gasleft();
            uint256 t = Arena.top(sp);
            uint256 grown = t - a0;
            mt.stepsGas += g;
            if (g > mt.stepGas) mt.stepGas = g;
            if (grown > mt.stepGrowth) mt.stepGrowth = grown;
            mt.done += 1;
            if (t >= full && mt.done < maxSteps && m.mode != Runs.DONE) _midFlush(m, mt);
        }
    }

    function _midFlush(Machine memory m, Meter memory mt) private {
        uint256 frames = m.depth - m.low;
        uint256 size = Arena.top(m.sp) - (m.sp + HEADER);
        uint256 g0 = gasleft();
        Arena.flush(m);
        uint256 g = g0 - gasleft();
        mt.midFlushes += 1;
        if (g > mt.midFlushGas) {
            mt.midFlushGas = g;
            mt.midFlushFrames = frames;
            mt.midFlushArena = size;
        }
    }

    function _end(Machine memory m, Meter memory mt) private {
        mt.endArena = Arena.top(m.sp) - (m.sp + HEADER);
        mt.endFlushFrames = m.mode == Runs.DONE ? 0 : m.depth - m.low;
        uint256 g0 = gasleft();
        Arena.flush(m);
        mt.endFlushGas = g0 - gasleft();
        g0 = gasleft();
        Runs.save(m);
        mt.saveGas = g0 - gasleft();
    }
}

/// The owner of measured runs, as an instance owns its runs: it begins,
/// seals and moves them, gives their parts through `partLabels`, and
/// measures one evaluator call around that call. Part `i`'s label hashes are
/// `keccak256(abi.encode(SALT, i, k))` for `k` 0, 1 and 2.
contract RunOwner is IFormPartSource {
    FormEvaluator internal immutable EV;
    bytes32 internal immutable SALT;

    constructor(FormEvaluator ev, bytes32 salt) {
        EV = ev;
        SALT = salt;
    }

    function partLabels(uint256 index) external view returns (bytes32, bytes32, bytes32) {
        return (
            keccak256(abi.encode(SALT, index, uint256(0))),
            keccak256(abi.encode(SALT, index, uint256(1))),
            keccak256(abi.encode(SALT, index, uint256(2)))
        );
    }

    function start(
        uint256 runId,
        bytes32 key,
        uint256 argument,
        IFormEvaluator.RunLabels calldata labels,
        uint256 count
    ) external {
        EV.begin(runId, key, argument, labels);
        EV.seal(runId, count);
    }

    /// Does `n` steps, all of them: the run must not end before.
    function advance(uint256 runId, uint256 n) external {
        (IFormEvaluator.RunStatus status,, uint256 done) = EV.run(runId, n);
        require(done == n && status == IFormEvaluator.RunStatus.Running, "the run ended early");
    }

    /// Runs the run to its end in one call.
    function finish(uint256 runId) external {
        EV.run(runId, type(uint256).max);
    }

    /// The gas of one `run(runId, n)` call, counted from before the call to
    /// after it: the call, the access to the evaluator's account and the
    /// encoding of the call and of its answer.
    function measure(uint256 runId, uint256 n) external returns (uint256 used, uint256 done) {
        uint256 before = gasleft();
        (,, done) = EV.run(runId, n);
        used = before - gasleft();
    }

    /// `runMetered` of the evaluator, which must be a `MeteredEvaluator`.
    function meter(uint256 runId, uint256 n, uint256 fill) external returns (MeteredEvaluator.Meter memory) {
        return MeteredEvaluator(address(EV)).runMetered(runId, n, fill);
    }
}

/// Writes a group of one member into one buffer of a fixed size, node by
/// node in post-order, so that groups near the cap on code are written
/// without a copy for each node. Each node function returns the node's
/// offset in the node area; a child must be written before its parent. The
/// member's type is one `Rfl` node at offset 0 of the node area, and the body
/// is the node given to `finish`. The encodings are those of `Build`.
library GroupWriter {
    /// The offset of the node area of a group of one member: `5 + 9`.
    uint256 internal constant N0 = 14;

    struct G {
        bytes buf;
        uint256 len; // the bytes written, from the group's first byte
    }

    function start(uint256 capacity) internal pure returns (G memory g) {
        g.buf = new bytes(capacity);
        g.len = N0;
        _u8(g, 0x11); // the type: Rfl
    }

    /// The group, with the node at `body` as the root of the body.
    function finish(G memory g, uint256 body) internal pure returns (bytes memory b) {
        b = g.buf;
        uint256 end = g.len;
        g.len = 0;
        _u8(g, 0x01); // version
        _u32(g, 1); // one member
        _u8(g, 0x00); // not opaque
        _u32(g, N0); // the root of the type
        _u32(g, N0 + body); // the root of the body
        assembly ("memory-safe") {
            mstore(b, end)
        }
    }

    function _u8(G memory g, uint256 x) private pure {
        bytes memory buf = g.buf;
        uint256 at = g.len;
        require(at < buf.length, "the group is full");
        assembly ("memory-safe") {
            mstore8(add(add(buf, 0x20), at), x)
        }
        g.len = at + 1;
    }

    function _u32(G memory g, uint256 x) private pure {
        _u8(g, x >> 24);
        _u8(g, (x >> 16) & 0xff);
        _u8(g, (x >> 8) & 0xff);
        _u8(g, x & 0xff);
    }

    /// The offset in the node area of the next node.
    function _here(G memory g) private pure returns (uint256) {
        return g.len - N0;
    }

    function var_(G memory g, uint256 i) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x00);
        _u32(g, i);
    }

    function refKey(G memory g, bytes32 key) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x01);
        for (uint256 i = 0; i < 32; i++) {
            _u8(g, uint8(key[i]));
        }
    }

    function let_(G memory g, uint8 q, uint256 v, uint256 f) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x03);
        _u8(g, q);
        _u32(g, o - v);
        _u32(g, o - f);
    }

    function lam(G memory g, uint8 q, uint256 f) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x07);
        _u8(g, q);
        _u32(g, o - f);
    }

    function app(G memory g, uint8 q, uint256 f, uint256 x) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x08);
        _u8(g, q);
        _u32(g, o - f);
        _u32(g, o - x);
    }

    function tup(G memory g, uint8 q, uint256 a, uint256 b) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x0A);
        _u8(g, q);
        _u32(g, o - a);
        _u32(g, o - b);
    }

    /// A `Lab` node whose label is `k`.
    function lab(G memory g, bytes memory k) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x0D);
        _u32(g, k.length);
        for (uint256 i = 0; i < k.length; i++) {
            _u8(g, uint8(k[i]));
        }
    }

    /// A `Lab` node whose label is `n` bytes `a`.
    function longLab(G memory g, uint256 n) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x0D);
        _u32(g, n);
        for (uint256 i = 0; i < n; i++) {
            _u8(g, 0x61);
        }
    }

    function efq(G memory g) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x0F);
    }

    function rfl(G memory g) internal pure returns (uint256 o) {
        o = _here(g);
        _u8(g, 0x11);
    }
}
