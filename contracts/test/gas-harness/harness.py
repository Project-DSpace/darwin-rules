#!/usr/bin/env python3
"""Gas and state checks of the form evaluator, on a local anvil node, with
real transactions.

  harness.py <rpc url> <artifacts dir> <out dir> <case.json>... [options]

<artifacts dir> holds FormStore.json, FormEvaluator.json and GasDriver.json
(forge artifacts) and, under src/, the source files that FormEvaluator.json
was compiled from. A case file is in the form that cases.py writes.

The harness deploys a FormStore, a FormEvaluator and a GasDriver (the owner
of the runs and their part source, test/gas/GasDriver.sol). For each case
it stores the case's groups and adds its parts, takes a snapshot, and runs
each mode from that snapshot. Each mode except `evaluate` begins and seals
run 1 of the driver, then sends `run` in transactions:

  single     one step a transaction.
  rows       as single, and each transaction is traced: the gas of each
             transaction by cause, and the row of MACHINE.md section 5.3
             that each step does.
  chunkK     transactions of `run(id, K)`, for a number K (chunk10, chunk100,
             chunk1000).
  one        one transaction of `run(id, 2^256 - 1)`: the whole run in one
             call.
  flushcut   a run cut right after a mid-call flush. The harness traces the
             calls of the run to count, for each step, the nodes and frames
             that it adds to the call's memory arena (see "Traces" below), and
             finds the step k after which a call that starts at step 0 holds
             `Arena.LIMIT` bytes or more. It then sends `run(id, k + 1)`: the
             call flushes after step k, does one more step and flushes at its
             end. Then `run(id, 1)`, and the rest in transactions of 1,000
             steps. With --verify-flush, the first call is traced before it is
             sent, and the trace must show exactly one mid-call flush, after
             exactly k steps.
  zero       one transaction of `run(id, 0)`: a call that does no step.
  repeat     `one`, then a second run (id 2) of the same case on the state
             that the first run left.
  evaluate   `evaluate` on the same inputs: by `eth_call`, and in a
             transaction for its gas.

The checks. After every transaction of a run, the harness walks the run's
saved state over RPC (class Saved): the head words of the run, every frame
below the depth, and every node that the mode's reference and the frames
reach (for a finished run, nothing: its reference is a result and its
frames are never read again). Every such node must read back from storage: its three words, read
with eth_getStorageAt, hash to its reference, and no reference in storage
carries the memory tag (bit 247). A node that a walk has read back is not
read again in later walks of the same run. Instead, the storage that each
transaction changed is read from the node (debug_traceTransaction with the
prestateTracer in diff mode), and a transaction that changes a word of a
node that was read back is a fault. At the end of each mode, the walk is
done again from nothing, and the run's status, result and step count must
equal those of the reference evaluator (the case file); `evaluate` must
answer the same. Any difference stops the harness with an error.

The output. Lines that start with GAS and CHECK, and one JSON file of
results for each case in <out dir>: for each mode, the transactions, the
steps, the gas used in total (the gasUsed of the receipts, begin and seal
not included) and the largest transaction with its steps.

Traces. The modes `rows` and `flushcut` use debug_traceCall with the struct
logger before the transaction is sent (a node without --steps-tracing gives
struct logs for a call, not for a sent transaction). The struct logger gives
pc, opcode, gas and depth for each opcode. The gas of an opcode is the drop
in gas to the next opcode of the same frame; for a call, the drop less the
gas the callee used (from the call tracer). For `flushcut`, the program
counters of four places in the evaluator's code are found from the source
map of FormEvaluator.json: the statements that move the arena's top by one
node (Values.sol) and by one frame (Machine.sol), the call of one step in
`Step._manyInArena`, and the mid-call flush in the same function.

Options:
  --modes m1,m2,...       the modes (default: single,chunk10,chunk100,
                          chunk1000,one,flushcut,evaluate)
  --single-max N          leave out single and rows for a case of more than
                          N steps (default 20000)
  --chunk10-max N         leave out chunk10 for a case of more than N steps
                          (default 200000)
  --one-gas G             the gas limit of a transaction (default
                          3,900,000,000; the node's block gas limit must be
                          higher). A mode whose one transaction would need
                          more is left out, with a line that says so.
  --trace-chunk N         the steps of each call that flushcut traces
                          (default 250)
  --verify-flush          trace the first call of flushcut (see above)
  --check-every N         walk the saved state after every N-th transaction
                          only (default 1: after every transaction)
"""
import json
import re
import sys
import time
import urllib.request
from collections import Counter, defaultdict

# ---------------------------------------------------------------- keccak

_RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
       0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
       0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
       0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
       0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
_M = (1 << 64) - 1


def _rol(x, n):
    return ((x << n) | (x >> (64 - n))) & _M if n else x


def _f(A):
    for rc in _RC:
        C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
        D = [C[(x - 1) % 5] ^ _rol(C[(x + 1) % 5], 1) for x in range(5)]
        A = [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]
        B = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2 * x + 3 * y) % 5] = _rol(A[x][y], _ROT[x][y])
        A = [[B[x][y] ^ ((~B[(x + 1) % 5][y]) & B[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        A[0][0] ^= rc
    return A


def _keccak_py(data: bytes) -> bytes:
    rate = 136
    p = bytearray(data)
    p.append(1)
    while len(p) % rate:
        p.append(0)
    p[-1] |= 0x80
    A = [[0] * 5 for _ in range(5)]
    for off in range(0, len(p), rate):
        blk = p[off:off + rate]
        for i in range(rate // 8):
            A[i % 5][i // 5] ^= int.from_bytes(blk[8 * i:8 * i + 8], 'little')
        A = _f(A)
    return b''.join(A[i % 5][i // 5].to_bytes(8, 'little') for i in range(4))


try:  # the same function, faster, when pycryptodome is installed
    from Crypto.Hash import keccak as _ck

    def keccak(data: bytes) -> bytes:
        return _ck.new(digest_bits=256, data=data).digest()
except ImportError:
    keccak = _keccak_py

assert keccak(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'
assert _keccak_py(b'abc') == keccak(b'abc')

# ---------------------------------------------------------------- RPC

URL = None


def _post(body):
    req = urllib.request.Request(URL, data=json.dumps(body).encode(), headers={'Content-Type': 'application/json'})
    return json.loads(urllib.request.urlopen(req, timeout=7200).read())


def rpc(method, params):
    r = _post({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': params})
    if 'error' in r:
        raise RuntimeError(f'{method}: {r["error"]}')
    return r['result']


def rpc_batch(calls):
    """Several calls in one request; the results in the order of the calls."""
    out = []
    for i in range(0, len(calls), 500):
        part = calls[i:i + 500]
        rs = _post([{'jsonrpc': '2.0', 'id': k, 'method': m, 'params': p} for k, (m, p) in enumerate(part)])
        rs = sorted(rs, key=lambda r: r['id'])
        for r in rs:
            if 'error' in r:
                raise RuntimeError(f'batch: {r["error"]}')
            out.append(r['result'])
    return out


def h2b(h):
    return bytes.fromhex(h[2:] if h.startswith('0x') else h)


def u(x):
    return x.to_bytes(32, 'big')


def sel(sig):
    return keccak(sig.encode())[:4]


LABELS_T = '(bytes32,bytes32,bytes32,bytes32,bytes32)'


def encode(types, vals):
    head_size = sum(160 if t == 'labels' else 32 for t in types)
    heads, tails = [], []
    tail_len = 0
    for t, v in zip(types, vals):
        if t == 'uint256':
            heads.append(u(v))
        elif t == 'bytes32':
            heads.append(h2b(v))
        elif t == 'address':
            heads.append(h2b(v).rjust(32, b'\0'))
        elif t == 'labels':
            heads.append(b''.join(h2b(x) for x in v))
        elif t == 'bytes':
            heads.append(u(head_size + tail_len))
            d = h2b(v)
            enc = u(len(d)) + d + b'\0' * ((-len(d)) % 32)
            tails.append(enc)
            tail_len += len(enc)
        elif t == 'parts':
            heads.append(u(head_size + tail_len))
            enc = u(len(v)) + b''.join(h2b(a) + h2b(b) + h2b(c) for a, b, c in v)
            tails.append(enc)
            tail_len += len(enc)
        else:
            raise ValueError(t)
    return b''.join(heads) + b''.join(tails)


ACCOUNT = None
TX_GAS = 3_900_000_000


def tx_of(to, data, gas):
    tx = {'from': ACCOUNT, 'data': '0x' + data.hex(), 'gas': hex(gas)}
    if to:
        tx['to'] = to
    return tx


class Failed(RuntimeError):
    """A transaction that failed; `out_of_gas` when it used its whole gas
    limit."""

    def __init__(self, h, used, limit):
        super().__init__(f'transaction failed: {h}, gasUsed {used} of {limit}')
        self.out_of_gas = used >= limit


def send(to, data, gas=None):
    gas = gas or TX_GAS
    h = rpc('eth_sendTransaction', [tx_of(to, data, gas)])
    r = None
    for _ in range(2000):
        r = rpc('eth_getTransactionReceipt', [h])
        if r is not None:
            break
        time.sleep(0.05)
    if r is None:
        raise RuntimeError(f'no receipt for {h}')
    if int(r['status'], 16) != 1:
        raise Failed(h, int(r['gasUsed'], 16), gas)
    return h, r


def gas_of(r):
    return int(r['gasUsed'], 16)


def call(to, data):
    return h2b(rpc('eth_call', [tx_of(to, data, TX_GAS), 'latest']))


def storage(addr, slot):
    return int(rpc('eth_getStorageAt', [addr, hex(slot), 'latest']), 16)


def storages(addr, slots):
    return [int(x, 16) for x in rpc_batch([('eth_getStorageAt', [addr, hex(s), 'latest']) for s in slots])]


_codes = {}


def code(addr):
    if addr not in _codes:
        _codes[addr] = h2b(rpc('eth_getCode', [addr, 'latest']))
    return _codes[addr]


def intrinsic(data):
    return 21000 + sum(4 if b == 0 else 16 for b in data)


def struct_logs(to, data):
    """The struct logs of a call on the latest state, as a transaction from
    ACCOUNT would run it."""
    tr = rpc('debug_traceCall', [tx_of(to, data, TX_GAS), 'latest',
                                 {'disableStack': True, 'disableStorage': True, 'enableMemory': False,
                                  'enableReturnData': False}])
    if tr.get('failed'):
        raise RuntimeError('the traced call fails')
    return tr

# ---------------------------------------------------------------- traces

CALLS = {'CALL', 'STATICCALL', 'DELEGATECALL', 'CALLCODE', 'CREATE', 'CREATE2'}
ENDS = {'STOP', 'RETURN', 'REVERT', 'INVALID', 'SELFDESTRUCT'}
SSTORE_CLASS = {22100: 'new_cold', 20000: 'new_warm', 5000: 'change_cold', 2900: 'change_warm',
                2200: 'same_cold', 100: 'same_warm'}


def flatten(call_trace):
    out = []

    def walk(c, depth):
        out.append((c.get('to', '').lower(), int(c.get('gasUsed', '0x0'), 16), c.get('type'), depth))
        for s in c.get('calls', []) or []:
            walk(s, depth + 1)
    walk(call_trace, 1)
    return out


def traced_send(to, data, names):
    """Traces a call, sends it as a transaction, and gives the gas of the
    transaction by cause and by frame."""
    tr = struct_logs(to, data)
    calls = flatten(rpc('debug_traceCall', [tx_of(to, data, TX_GAS), 'latest', {'tracer': 'callTracer'}]))
    h, receipt = send(to, data)
    logs = tr['structLogs']
    n = len(logs)
    nxt = [None] * n
    open_at = {}
    for i in range(n - 1, -1, -1):
        d = logs[i]['depth']
        nxt[i] = open_at.get(d)
        open_at[d] = i
        for k in [k for k in open_at if k > d]:
            del open_at[k]
    cat = Counter()
    cnt = Counter()
    frame_gas = Counter()
    restops = Counter()
    stack = []
    call_i = 0
    prev_depth = 0
    for i, lg in enumerate(logs):
        d = lg['depth']
        if d > prev_depth:
            stack.append(calls[call_i])
            call_i += 1
        elif d < prev_depth:
            for _ in range(prev_depth - d):
                stack.pop()
        prev_depth = d
        frame = names.get(stack[-1][0], stack[-1][0])
        if d == 1:
            frame = 'top:' + frame
        op = lg['op']
        k = nxt[i]
        mem = 0
        if op in CALLS and i + 1 < n and logs[i + 1]['depth'] > d:
            callee_used = calls[call_i][1]
            cost = lg['gas'] - logs[k]['gas'] - callee_used if k is not None else lg['gasCost']
        elif k is not None and op not in ENDS:
            cost = lg['gas'] - logs[k]['gas']
        else:
            cost = lg['gasCost']
        if op in ('MLOAD', 'MSTORE', 'MSTORE8') and cost > 3:
            # These cost 3 and memory expansion only, so the part above 3
            # is memory expansion. The expansion that other opcodes cause
            # (KECCAK256, the copies, the calls, RETURN) stays in their cause.
            mem = cost - 3
        base = cost - mem
        if mem:
            cat['memory expansion'] += mem
        if op == 'SSTORE':
            c = SSTORE_CLASS.get(base, f'sstore_{base}')
            cnt['sstore ' + c] += 1
            if c.endswith('_cold'):
                cat['storage write'] += base - 2100
                cat['cold slot (write)'] += 2100
            else:
                cat['storage write'] += base
        elif op == 'SLOAD':
            if base >= 2100:
                cnt['sload cold'] += 1
                cat['storage read'] += 100
                cat['cold slot (read)'] += base - 100
            else:
                cnt['sload warm'] += 1
                cat['storage read'] += base
        elif op in ('TLOAD', 'TSTORE'):
            cnt[op.lower()] += 1
            cat['transient storage'] += base
        elif op in ('KECCAK256', 'SHA3'):
            cnt['keccak'] += 1
            cat['hashing'] += base
        elif op == 'EXTCODECOPY':
            cnt['extcodecopy'] += 1
            if base >= 2600:
                cnt['extcodecopy cold'] += 1
                cat['code read'] += base - 2500
                cat['cold account'] += 2500
            else:
                cat['code read'] += base
        elif op in ('EXTCODESIZE', 'EXTCODEHASH', 'BALANCE'):
            cnt[op.lower()] += 1
            if base >= 2600:
                cat['cold account'] += 2500
                cat['calls'] += base - 2500
            else:
                cat['calls'] += base
        elif op in CALLS:
            cnt[op.lower()] += 1
            if base >= 2600 and op != 'CREATE' and op != 'CREATE2':
                cat['cold account'] += 2500
                cat['calls'] += base - 2500
            else:
                cat['calls'] += base
        else:
            cat['rest'] += base
            restops[op] += base
        frame_gas[frame] += cost
    execution = sum(cat.values())
    gas_used = gas_of(receipt)
    if tr['gas'] != gas_used:
        print(f'NOTE the traced call used {tr["gas"]} gas and the transaction {gas_used}', flush=True)
    intr = intrinsic(data)
    return h, receipt, {'gasUsed': gas_used, 'intrinsic': intr, 'execution': execution,
                        'refund': intr + execution - gas_used, 'cat': dict(cat), 'cnt': dict(cnt),
                        'frames': dict(frame_gas), 'ops': n, 'restops': dict(restops)}

# ---------------------------------------------------------------- source map


def _instructions(code_bytes):
    """The program counter of each instruction, in order."""
    pcs = []
    i = 0
    while i < len(code_bytes):
        pcs.append(i)
        op = code_bytes[i]
        i += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    return pcs


def _source_map(sm):
    out = []
    s = l = f = 0
    j = '-'
    for item in sm.split(';'):
        fs = item.split(':')
        if len(fs) > 0 and fs[0] != '':
            s = int(fs[0])
        if len(fs) > 1 and fs[1] != '':
            l = int(fs[1])
        if len(fs) > 2 and fs[2] != '':
            f = int(fs[2])
        if len(fs) > 3 and fs[3] != '':
            j = fs[3]
        out.append((s, l, f, j))
    return out


OPCODES = {0x01: 'ADD', 0x52: 'MSTORE', 0x56: 'JUMP', 0x57: 'JUMPI'}


class Places:
    """Program counters of places in the evaluator's runtime code, from the
    source map of FormEvaluator.json and the source files in <artifacts
    dir>/src (the files the artifact was compiled from)."""

    def __init__(self, art):
        ev = json.load(open(f'{art}/FormEvaluator.json'))
        ids = json.load(open(f'{art}/source-ids.json'))
        self.src = {}
        for name in ('eval/Values.sol', 'eval/Machine.sol', 'eval/Step.sol', 'eval/Arena.sol'):
            self.src[name] = open(f'{art}/src/{name}', 'rb').read()
        self.ids = ids
        code_bytes = h2b(ev['deployedBytecode']['object'])
        pcs = _instructions(code_bytes)
        sm = _source_map(ev['deployedBytecode']['sourceMap'])
        # The code ends with the compiler's metadata, which the source map
        # does not cover.
        if len(sm) > len(pcs):
            raise RuntimeError(f'the source map has {len(sm)} entries and the code {len(pcs)} instructions')
        pcs = pcs[:len(sm)]
        self.code = code_bytes
        self.pcs = pcs
        self.sm = sm
        src_v = self.src['eval/Values.sol'].decode()
        src_m = self.src['eval/Machine.sol'].decode()
        src_a = self.src['eval/Arena.sol'].decode()
        self.node_size = int(re.search(r'ARENA_NODE_SIZE = (0x[0-9a-fA-F]+|\d+);', src_v).group(1), 0)
        self.frame_size = int(re.search(r'ARENA_FRAME_SIZE = (0x[0-9a-fA-F]+|\d+);', src_m).group(1), 0)
        self.limit = int(re.search(r'uint256 internal constant LIMIT = (\d+);', src_a).group(1))
        many = self._function('eval/Step.sol', '_manyInArena')
        self.node = (
            self._find('eval/Values.sol', 'mstore(sp, add(p, ARENA_NODE_SIZE))', 'MSTORE')
            or self._find_bump_mstore('eval/Values.sol', 'mstore(sp, add(p, ARENA_NODE_SIZE))', self.node_size)
        )
        self.frame = (
            self._find('eval/Machine.sol', 'mstore(sp, add(p, ARENA_FRAME_SIZE))', 'MSTORE')
            or self._find_bump_mstore('eval/Machine.sol', 'mstore(sp, add(p, ARENA_FRAME_SIZE))', self.frame_size)
        )
        # Under via_ir, `++done` has no dedicated span in the source map; the
        # reserve check `if (t > reserve) revert()` immediately before it runs
        # once per completed step, after `Step.one` and before any mid-call flush.
        self.step = (
            self._find('eval/Step.sol', '++done', None, None, many)
            or self._find('eval/Step.sol', 'if (t > reserve) revert()', 'JUMPI', None, many)
        )
        # The jump into `Arena.flush` from its call in `_manyInArena`. Under
        # via_ir, the jump's span is the argument `m` inside `Arena.flush(m)`.
        self.mid = (
            self._find('eval/Step.sol', 'Arena.flush(m)', 'JUMP', 'i', many)
            or self._find_within_call('eval/Step.sol', 'Arena.flush(m)', 'JUMP', 'i', many)
        )
        print(f'PLACES node {sorted(self.node)}, frame {sorted(self.frame)}, step {sorted(self.step)}, '
              f'mid-call flush {sorted(self.mid)}; node {self.node_size} bytes, frame {self.frame_size} bytes, '
              f'LIMIT {self.limit} bytes', flush=True)
        for name, v in (('node', self.node), ('frame', self.frame), ('step', self.step), ('mid-call flush', self.mid)):
            if not v:
                raise RuntimeError(f'no instruction of the {name} place in the source map')

    def _function(self, name, fn):
        text = self.src[name]
        a = text.index(f'function {fn}('.encode())
        b = text.index(b'\n    }\n', a)
        return a, b

    def _find(self, name, snippet, op, jump=None, within=None):
        fid = self.ids[name]
        text = self.src[name]
        want = snippet.encode()
        found = set()
        for k, (s, l, f, j) in enumerate(self.sm):
            if f != fid or text[s:s + l] != want:
                continue
            if within and not (within[0] <= s < within[1]):
                continue
            if op and OPCODES.get(self.code[self.pcs[k]]) != op:
                continue
            if jump and j != jump:
                continue
            found.add(self.pcs[k])
        return found

    def _find_bump_mstore(self, name, snippet, step_bytes):
        """Under via_ir, every instruction of an inline assembly block shares
        the block's span; pick the MSTORE that advances the arena header by
        `step_bytes` (preceded within four instructions by PUSH1 step_bytes
        and ADD in the same block)."""
        fid = self.ids[name]
        text = self.src[name]
        pos = text.index(snippet.encode())
        found = set()
        for k, (s, l, f, _j) in enumerate(self.sm):
            if f != fid or not (s <= pos < s + l):
                continue
            if OPCODES.get(self.code[self.pcs[k]]) != 'MSTORE':
                continue
            saw_push = saw_add = False
            for m in range(max(0, k - 5), k):
                if self.sm[m][:3] != (s, l, f):
                    continue
                op = self.code[self.pcs[m]]
                if op == 0x60 and self.code[self.pcs[m] + 1] == step_bytes:
                    saw_push = True
                elif saw_push and op == 0x01:
                    saw_add = True
            if saw_add:
                found.add(self.pcs[k])
        return found

    def _find_within_call(self, name, snippet, op, jump, within):
        """Matches instructions whose source span lies inside `snippet` within
        `within` (for via_ir calls whose jump carries an argument's span)."""
        fid = self.ids[name]
        text = self.src[name]
        a = text.index(snippet.encode(), within[0], within[1])
        b = a + len(snippet.encode())
        found = set()
        for k, (s, l, f, j) in enumerate(self.sm):
            if f != fid or not (a <= s and s + l <= b):
                continue
            if op and OPCODES.get(self.code[self.pcs[k]]) != op:
                continue
            if jump and j != jump:
                continue
            found.add(self.pcs[k])
        return found


def arena_steps(places, logs):
    """For a traced call of `run`: for each step, the nodes and frames it
    added to the arena, and the number of steps before each mid-call
    flush. Only the opcodes of the evaluator's own frame (depth 2) count. A
    step ends where the code of `++done` in `Step._manyInArena` is entered,
    and a mid-call flush is the jump into `Arena.flush` from that function."""
    steps = []
    mids = []
    nodes = frames = 0
    prev = None
    for lg in logs:
        if lg['depth'] != 2:
            continue
        pc = lg['pc']
        if pc in places.step:
            if prev not in places.step:
                steps.append((nodes, frames))
                nodes = frames = 0
        elif pc in places.mid:
            mids.append(len(steps))
        elif lg['op'] == 'MSTORE':
            if pc in places.node:
                nodes += 1
            elif pc in places.frame:
                frames += 1
        prev = pc
    if nodes or frames:
        raise RuntimeError(f'{nodes} nodes and {frames} frames after the last step of a traced call')
    return steps, mids


# ---------------------------------------------------------------- the state of a run

RUNS = keccak(b'FormEvaluator.runs')
NODES = keccak(b'FormEvaluator.nodes')
TAGS = {0x00: 'Var', 0x01: 'RefKey', 0x02: 'Ann', 0x03: 'Let', 0x04: 'Typ', 0x05: 'Min', 0x06: 'All',
        0x07: 'Lam', 0x08: 'App', 0x09: 'Sig', 0x0A: 'Tup', 0x0B: 'Prj', 0x0C: 'Enu', 0x0D: 'Lab',
        0x0E: 'Mat', 0x0F: 'Efq', 0x10: 'Eql', 0x11: 'Rfl', 0x12: 'Rwt', 0x13: 'RefPos'}
CASE_TREE = {0x07, 0x0B, 0x0E, 0x0F}
CLOSURE_TAGS = {0x07, 0x0B, 0x0E, 0x0F, 0x04, 0x06, 0x09, 0x0C, 0x10}
MEM = 1 << 247
HASH_BITS = (1 << 208) - 1
PROOF_REF = (2 << 248) | (1 << 240)
RUN_WORDS = 13


def run_base(owner, run_id):
    return int.from_bytes(keccak(h2b(owner).rjust(32, b'\0') + u(run_id) + RUNS), 'big')


def frames_base(B):
    return int.from_bytes(keccak(u(B)), 'big')


def node_base(ref):
    return int.from_bytes(keccak(u(ref) + NODES), 'big')


def make(meta, w0, w1, w2):
    return meta | (int.from_bytes(keccak(u(meta) + u(w0) + u(w1) + u(w2)), 'big') & HASH_BITS)


def children(x, w0, w1, w2):
    k = x >> 248
    out = []
    if k in (3, 9):
        out.append(w0)
    if k in (3, 9, 4, 5, 8):
        out.append(w1)
    if k == 9 and w2 != 1:
        out.append(w2)
    return out


class Saved:
    """The saved state of one run, walked over RPC (see the module's
    description). `after(h)` walks it after the transaction `h`."""

    def __init__(self, ev, owner, run_id):
        self.ev = ev
        self.run_id = run_id
        self.B = run_base(owner, run_id)
        self.F = frames_base(self.B)
        self.ok = set()
        self.slot_of = {}
        self.frames = {}
        self.walks = 0
        self.read_back = 0

    def fault(self, msg):
        raise AssertionError(f'run {self.run_id}: {msg}')

    def changed(self, h):
        """The evaluator's storage slots that the transaction h changed."""
        d = rpc('debug_traceTransaction', [h, {'tracer': 'prestateTracer', 'tracerConfig': {'diffMode': True}}])
        pre = d.get('pre', {}).get(self.ev, {}).get('storage', {}) or {}
        post = d.get('post', {}).get(self.ev, {}).get('storage', {}) or {}
        out = {}
        for s in set(pre) | set(post):
            a, b = int(pre.get(s, '0x0'), 16), int(post.get(s, '0x0'), 16)
            if a != b:
                out[int(s, 16)] = (a, b)
        return out

    def frame_index(self, s):
        d = s - self.F
        return d // 2 if 0 <= d < (1 << 64) else None

    def after(self, hs=None):
        """Walks the saved state after the transactions hs, sent since the
        last walk (None: from nothing, with nothing taken as read back).
        Returns (nodes read back in this walk, slots that hs wrote outside
        the run's words, its frames and the nodes the walk reached)."""
        changed = {}
        for h in hs or []:
            for s, (a, b) in self.changed(h).items():
                changed[s] = (changed.get(s, (a, b))[0], b)
        if hs is None:
            self.ok = set()
            self.slot_of = {}
            self.frames = {}
        for s, (a, b) in changed.items():
            if s in self.slot_of:
                self.fault(f'a transaction changed word {s - node_base(self.slot_of[s])} of the node '
                           f'{self.slot_of[s]:#x}, read back earlier: {a:#x} to {b:#x}')
            i = self.frame_index(s)
            if i is not None:
                self.frames.pop(i, None)
        head, ref, _, depth = storages(self.ev, [self.B, self.B + 1, self.B + 2, self.B + 3])
        mode = (head >> 8) & 0xff
        roots = []
        if mode == 4:
            # A finished run: its reference is a result, and its frames are
            # never read again (a run that ends Stuck can keep a depth).
            depth = 0
        else:
            roots.append(ref)
        need = [i for i in range(depth) if i not in self.frames]
        if need:
            ws = storages(self.ev, [self.F + 2 * i + k for i in need for k in (0, 1)])
            for n, i in enumerate(need):
                self.frames[i] = (ws[2 * n], ws[2 * n + 1])
        for i in range(depth):
            w0, w1 = self.frames[i]
            if not (1 <= (w0 >> 248) <= 9):
                self.fault(f'frame {i} has no kind: {w0:#x}')
            roots.append(w1)
        new = 0
        todo = roots
        while todo:
            batch = []
            for x in todo:
                if x == 0 or x == PROOF_REF or x in self.ok or x in batch:
                    continue
                if x & MEM:
                    self.fault(f'a memory reference in storage: {x:#x}')
                k = x >> 248
                if not (1 <= k <= 9) or k == 2:
                    self.fault(f'a reference with no kind: {x:#x}')
                batch.append(x)
            if not batch:
                break
            bases = [node_base(x) for x in batch]
            ws = storages(self.ev, [b + k for b in bases for k in (0, 1, 2)])
            todo = []
            for n, x in enumerate(batch):
                w0, w1, w2 = ws[3 * n:3 * n + 3]
                if make(x & ~HASH_BITS, w0, w1, w2) != x:
                    self.fault(f'node {x:#x} does not read back: {w0:#x} {w1:#x} {w2:#x}')
                self.ok.add(x)
                for k in (0, 1, 2):
                    self.slot_of[bases[n] + k] = x
                new += 1
                todo += children(x, w0, w1, w2)
        outside = sum(1 for s in changed if s not in self.slot_of and self.frame_index(s) is None
                      and not (0 <= s - self.B < RUN_WORDS))
        self.walks += 1
        self.read_back += new
        return new, outside

    def reachable(self):
        """A walk from nothing; the number of nodes the saved state reaches."""
        self.after(None)
        return len(self.ok)

# ---------------------------------------------------------------- rows


def node_bytes(ptr, k=10):
    addr = '0x' + ((ptr >> 32) & ((1 << 160) - 1)).to_bytes(20, 'big').hex()
    off = ptr & 0xffffffff
    c = code(addr)
    return c[1 + off:1 + off + k], addr, off


def tag_at(ptr):
    return node_bytes(ptr, 1)[0][0]


def u32(b, i):
    return int.from_bytes(b[i:i + 4], 'big')


def head_tag(ptr):
    b, addr, off = node_bytes(ptr)
    base = ptr & ~0xffffffff
    while b[0] == 0x08:
        off -= u32(b, 2)
        b, _, _ = node_bytes(base | off)
    return b[0]


def lazy_mark(ref):
    k = ref >> 248
    return '+expand list' if k == 7 else '+expand number' if k == 6 else ''


def row_of(ev, owner, run_id):
    """The row of MACHINE.md section 5.3 that the next step does."""
    B = run_base(owner, run_id)
    head = storage(ev, B)
    status, mode, t = head & 0xff, (head >> 8) & 0xff, (head >> 16) & ((1 << 192) - 1)
    r = storage(ev, B + 1)
    j = storage(ev, B + 2)
    depth = storage(ev, B + 3)
    F = frames_base(B)
    if status != 2:
        return None
    if mode == 1:  # Eval
        b, _, _ = node_bytes(t)
        tag = b[0]
        if tag == 0x00:
            return 'E1 Var'
        if tag in (0x01, 0x13):
            return 'E2 Ref' + (' (key)' if tag == 0x01 else ' (position)')
        if tag == 0x02:
            return 'E3 Ann'
        if tag == 0x03:
            return 'E4 Let' + (' Q0' if b[1] == 0 else ' live')
        if tag in CLOSURE_TAGS:
            return 'E5 closure'
        if tag == 0x0D:
            return 'E6 Lab'
        if tag == 0x11:
            return 'E7 Rfl'
        if tag == 0x05:
            return 'E8 Min'
        if tag == 0x08:
            return 'E9 App'
        if tag == 0x0A:
            return 'E10 Tup' + (' Q0' if b[1] == 0 else ' live')
        if tag == 0x12:
            return 'E11 Rwt'
        return 'E? ' + TAGS.get(tag, hex(tag))
    if mode == 2:  # Return
        if depth == 0:
            return 'R0 finish' + lazy_mark(r)
        w0 = storage(ev, F + 2 * (depth - 1))
        w1 = storage(ev, F + 2 * (depth - 1) + 1)
        kind, q = w0 >> 248, (w0 >> 240) & 0xff
        names = {1: 'R1 Arg', 2: 'R2 Fun', 3: 'R3 Give', 4: 'R4 TupA', 5: 'R5 TupB', 6: 'R6 LetV', 7: 'R7 RwtE',
                 8: 'R8 MinA', 9: 'R9 MinB'}
        name = names.get(kind, f'R? {kind}')
        f = s = None
        if kind == 1 and q == 0:
            f, s = r, None
        elif kind == 2:
            f, s = w1, r
        elif kind == 3:
            f, s = r, w1
        elif kind == 1:
            return name + ' live'
        if f is None:
            return name
        fk = f >> 248
        if fk == 5:
            return name + ' / A4 waiting'
        if fk != 4:
            return name + ' / A5'
        tw = storage(ev, node_base(f))
        ft = tag_at(tw)
        if ft == 0x07:
            return name + ' / A1 Lam'
        if ft == 0x0B:
            return name + ' / A2 Prj' + (lazy_mark(s) if s is not None else '')
        if ft == 0x0E:
            return name + ' / A3 Mat'
        return name + ' / A5'
    if mode == 3:  # Walk
        b, _, off = node_bytes(t)
        tag = b[0]
        if tag in CASE_TREE:
            if j == 0:
                return 'W5 waiting'
            if tag == 0x07:
                return 'W1 Lam'
            if tag == 0x0B:
                w1 = storage(ev, F + 2 * (depth - 1) + 1)
                return 'W2 Prj' + lazy_mark(w1)
            if tag == 0x0E:
                return 'W3 Mat'
            return 'W4 Efq'
        if tag == 0x08:
            base = t & ~0xffffffff
            x = base | (off - u32(b, 6))
            if tag_at(x) == 0x00 and head_tag(base | (off - u32(b, 2))) in CASE_TREE:
                return 'W6 match'
            return 'W7 leaf'
        return 'W7 leaf'
    return f'mode {mode}'

# ---------------------------------------------------------------- main


def add(a, b):
    for k, v in b.items():
        a[k] += v


def summary_line(tag, res):
    parts = ', '.join(f'{k} {v}' for k, v in sorted(res['cat'].items(), key=lambda kv: -kv[1]))
    cnt = ', '.join(f'{k} {v}' for k, v in sorted(res['cnt'].items()))
    rest = ', '.join(f'{k} {v}' for k, v in sorted(res.get('restops', {}).items(), key=lambda kv: -kv[1])[:10])
    return (f'{tag}: gasUsed {res["gasUsed"]}, intrinsic {res["intrinsic"]}, execution {res["execution"]}, '
            f'refund {res["refund"]} | {parts} | counts: {cnt} | frames: {res["frames"]} | rest by opcode: {rest}')


def option(args, name, default, conv=int):
    if name in args:
        i = args.index(name)
        v = conv(args[i + 1])
        del args[i:i + 2]
        return v
    return default


def main():
    global URL, ACCOUNT, TX_GAS
    args = sys.argv[1:]
    modes = option(args, '--modes', 'single,chunk10,chunk100,chunk1000,one,flushcut,evaluate', str).split(',')
    single_max = option(args, '--single-max', 20000)
    chunk10_max = option(args, '--chunk10-max', 200000)
    TX_GAS = option(args, '--one-gas', TX_GAS)
    trace_chunk = option(args, '--trace-chunk', 250)
    check_every = option(args, '--check-every', 1)
    verify_flush = '--verify-flush' in args
    if verify_flush:
        args.remove('--verify-flush')
    URL, art, out = args[0], args[1], args[2]
    cases = args[3:]
    ACCOUNT = rpc('eth_accounts', [])[0]
    places = Places(art) if 'flushcut' in modes else None

    def bytecode(name):
        return h2b(json.load(open(f'{art}/{name}.json'))['bytecode']['object'])

    _, r = send(None, bytecode('FormStore'))
    store = r['contractAddress'].lower()
    _, r = send(None, bytecode('FormEvaluator') + encode(['address'], [store]))
    ev = r['contractAddress'].lower()
    _, r = send(None, bytecode('GasDriver') + encode(['address'], [ev]))
    drv = r['contractAddress'].lower()
    names = {store: 'store', ev: 'evaluator', drv: 'driver'}
    print(f'GAS deployed store {store} evaluator {ev} driver {drv}', flush=True)
    base_snap = rpc('evm_snapshot', [])
    MAX = (1 << 256) - 1
    for path in cases:
        cs = json.load(open(path))
        name = cs['name']
        rpc('evm_revert', [base_snap])
        base_snap = rpc('evm_snapshot', [])
        g_gas = 0
        for g in cs['groups']:
            _, r = send(store, sel('store(bytes)') + encode(['bytes'], [g]))
            g_gas += gas_of(r)
        parts = cs['parts']
        p_gas = 0
        for i in range(0, len(parts), 200):
            _, r = send(drv, sel('addParts(bytes32[3][])') + encode(['parts'], [parts[i:i + 200]]))
            p_gas += gas_of(r)
        total = int(cs['steps'])
        want = (int(cs['status']), int(cs['result'], 16), total)
        print(f'GAS {name}: {len(cs["groups"])} groups stored, {g_gas} gas; {len(parts)} parts added, {p_gas} gas; '
              f'reference steps {total}', flush=True)
        case_snap = rpc('evm_snapshot', [])
        labels = cs['labels']
        arg = int(cs['argument'])
        result = {'name': name, 'steps': total, 'parts': len(parts), 'groupsGas': g_gas, 'modes': {}}

        def fresh():
            nonlocal case_snap
            rpc('evm_revert', [case_snap])
            case_snap = rpc('evm_snapshot', [])

        def begin_seal(run_id):
            return send(drv, sel(f'beginSeal(uint256,bytes32,uint256,{LABELS_T},uint256)') + encode(
                ['uint256', 'bytes32', 'uint256', 'labels', 'uint256'], [run_id, cs['entryKey'], arg, labels, len(parts)]))

        def run_data(run_id, k):
            return sel('run(uint256,uint256)') + encode(['uint256', 'uint256'], [run_id, k])

        def head(run_id):
            B = run_base(drv, run_id)
            h0, r1, _, _, steps = storages(ev, [B, B + 1, B + 2, B + 3, B + 4])
            return h0 & 0xff, r1, steps

        def final(mode, run_id, saved):
            st, res, steps = head(run_id)
            got = (st, res if st == 3 else 0, steps)
            if got != want:
                raise AssertionError(f'{name} {mode}: status, result, steps {got} against the reference {want}')
            nodes = saved.reachable()
            print(f'CHECK {name} {mode}: status {st}, result {got[1]:#x}, steps {steps} equal the reference; '
                  f'{saved.walks} walks of the saved state, {saved.read_back} nodes read back, every node reached '
                  f'read back; at the end {nodes} nodes reached', flush=True)

        def stepped(mode, run_id, sizes, saved, verify=None):
            """Sends run(run_id, k) for each k that sizes gives (a function of
            the number of transactions sent and the steps done) until the run
            ends; walks the saved state as --check-every says."""
            txs = []
            n = 0
            done = 0
            outside = 0
            pending = []
            while True:
                st, _, done = head(run_id)
                if st != 2:
                    break
                k = sizes(n, done)
                data = run_data(run_id, k)
                if verify and n == 0:
                    verify(data)
                h, r = send(drv, data)
                n += 1
                _, _, after = head(run_id)
                txs.append((gas_of(r), after - done))
                pending.append(h)
                if n % check_every == 0:
                    _, o = saved.after(pending)
                    outside += o
                    pending = []
                if n > 4_000_000:
                    raise RuntimeError('too many transactions')
            if pending:
                outside += saved.after(pending)[1]
            gas = sum(g for g, _ in txs)
            big = max(txs)
            print(f'GAS {name} {mode}: {len(txs)} transactions, {done} steps, gasUsed {gas}, a step {gas / done:.0f}, '
                  f'largest transaction {big[0]} ({big[1]} steps); slots written outside the saved state {outside}',
                  flush=True)
            return {'transactions': len(txs), 'steps': done, 'gasUsed': gas, 'largest': big[0],
                    'largestSteps': big[1], 'outside': outside,
                    'perTx': txs if len(txs) <= 100000 else None}

        for mode in modes:
            fresh()
            t0 = time.time()
            res = None
            if mode in ('single', 'rows') and total > single_max:
                print(f'GAS {name} {mode}: left out, {total} steps is more than --single-max {single_max}', flush=True)
                continue
            if mode == 'chunk10' and total > chunk10_max:
                print(f'GAS {name} {mode}: left out, {total} steps is more than --chunk10-max {chunk10_max}', flush=True)
                continue
            if mode in ('single',) or mode.startswith('chunk'):
                k = 1 if mode == 'single' else int(mode[5:])
                begin_seal(1)
                saved = Saved(ev, drv, 1)
                res = stepped(mode, 1, lambda n, done, k=k: k, saved)
                final(mode, 1, saved)
            elif mode == 'rows':
                h, r = begin_seal(1)
                saved = Saved(ev, drv, 1)
                tot, totc, frames, restops = Counter(), Counter(), Counter(), Counter()
                rows = defaultdict(lambda: {'n': 0, 'gasUsed': 0, 'execution': 0, 'cat': Counter(), 'cnt': Counter()})
                gas_sum = exec_sum = intr_sum = n = 0
                per_step = []
                while head(1)[0] == 2:
                    row = row_of(ev, drv, 1)
                    h, r, a = traced_send(drv, run_data(1, 1), names)
                    saved.after([h])
                    n += 1
                    gas_sum += a['gasUsed']
                    exec_sum += a['execution']
                    intr_sum += a['intrinsic']
                    add(tot, a['cat'])
                    add(totc, a['cnt'])
                    add(frames, a['frames'])
                    add(restops, a['restops'])
                    rr = rows[row]
                    rr['n'] += 1
                    rr['gasUsed'] += a['gasUsed']
                    rr['execution'] += a['execution']
                    add(rr['cat'], a['cat'])
                    add(rr['cnt'], a['cnt'])
                    c = a['cnt']
                    per_step.append([row, a['gasUsed'], c.get('sstore new_cold', 0) + c.get('sstore new_warm', 0),
                                     c.get('sstore change_cold', 0) + c.get('sstore change_warm', 0),
                                     c.get('sstore same_cold', 0) + c.get('sstore same_warm', 0)])
                final(mode, 1, saved)
                print(f'GAS {name} rows: {n} steps, gasUsed {gas_sum}, execution {exec_sum}, a step {gas_sum / n:.0f}, '
                      f'largest transaction {max(x[1] for x in per_step)}', flush=True)
                print(f'GAS {name} rows cat: ' + ', '.join(f'{k} {v}' for k, v in sorted(tot.items(), key=lambda kv: -kv[1])), flush=True)
                print(f'GAS {name} rows cnt: ' + ', '.join(f'{k} {v}' for k, v in sorted(totc.items())), flush=True)
                print(f'GAS {name} rows frames: {dict(frames)}; intrinsic {intr_sum}; refund {intr_sum + exec_sum - gas_sum}', flush=True)
                for row, rr in sorted(rows.items(), key=lambda kv: -kv[1]['n']):
                    c = rr['cnt']
                    new = c.get('sstore new_cold', 0) + c.get('sstore new_warm', 0)
                    print(f'GAS {name} row {row}: n {rr["n"]}, mean gasUsed {rr["gasUsed"] / rr["n"]:.0f}, '
                          f'new slots a step {new / rr["n"]:.2f}; cat a step: ' +
                          ', '.join(f'{k} {v / rr["n"]:.0f}' for k, v in sorted(rr['cat'].items(), key=lambda kv: -kv[1])), flush=True)
                res = {'transactions': n, 'steps': n, 'gasUsed': gas_sum, 'execution': exec_sum, 'cat': dict(tot),
                       'cnt': dict(totc), 'frames': dict(frames), 'restops': dict(restops),
                       'rows': {k: {'n': v['n'], 'gasUsed': v['gasUsed'], 'execution': v['execution'],
                                    'cat': dict(v['cat']), 'cnt': dict(v['cnt'])} for k, v in rows.items()},
                       'perStep': per_step, 'largest': max(x[1] for x in per_step)}
            elif mode in ('one', 'repeat'):
                begin_seal(1)
                saved = Saved(ev, drv, 1)
                try:
                    res = stepped('one', 1, lambda n, done: MAX, saved)
                except Failed as e:
                    if not e.out_of_gas:
                        raise
                    print(f'GAS {name} {mode}: left out, the one transaction needs more than --one-gas {TX_GAS} ({e})',
                          flush=True)
                    continue
                final('one', 1, saved)
                if mode == 'repeat':
                    begin_seal(2)
                    saved2 = Saved(ev, drv, 2)
                    res = {'first': res, 'second': stepped('repeat', 2, lambda n, done: MAX, saved2)}
                    final('repeat', 2, saved2)
            elif mode == 'flushcut':
                # The arena growth of each step, from traced calls.
                begin_seal(1)
                growth = []
                mids = []
                ops = 0
                cum = 0
                cut = None
                while head(1)[0] == 2:
                    st, _, done = head(1)
                    k = min(trace_chunk, total - done)
                    data = run_data(1, k)
                    tr = struct_logs(drv, data)
                    s, m = arena_steps(places, tr['structLogs'])
                    ops += len(tr['structLogs'])
                    mids += m
                    if len(s) != k:
                        raise RuntimeError(f'{name} flushcut: a traced call of {k} steps shows {len(s)} steps')
                    send(drv, data)
                    for nodes, frms in s:
                        growth.append((nodes, frms))
                        cum += nodes * places.node_size + frms * places.frame_size
                        if cum >= places.limit and cut is None and len(growth) < total:
                            cut = len(growth)
                    if cut is not None:
                        break
                big_n = max(g[0] for g in growth)
                big_f = max(g[1] for g in growth)
                big_b = max(g[0] * places.node_size + g[1] * places.frame_size for g in growth)
                print(f'GAS {name} flushcut: {len(growth)} steps traced, {ops} opcodes ({ops / len(growth):.0f} a step); '
                      f'the most nodes one step made {big_n}, the most frames one step pushed {big_f}, the most arena '
                      f'bytes of one step {big_b}; arena bytes after these steps {cum}; mid-call flushes in the traced '
                      f'calls {len(mids)}', flush=True)
                if mids:
                    raise AssertionError(f'{name} flushcut: a traced call of {trace_chunk} steps has a mid-call flush')
                result.setdefault('arena', {'steps': len(growth), 'mostNodes': big_n, 'mostFrames': big_f,
                                            'mostBytes': big_b, 'bytes': cum})
                if cut is None:
                    print(f'GAS {name} flushcut: left out, a call from step 0 to the end ({total} steps) stays under '
                          f'LIMIT ({cum} arena bytes)', flush=True)
                    continue
                fresh()
                begin_seal(1)
                saved = Saved(ev, drv, 1)

                def verify(data, cut=cut):
                    tr = struct_logs(drv, data)
                    s, m = arena_steps(places, tr['structLogs'])
                    if m != [cut] or len(s) != cut + 1:
                        raise AssertionError(f'{name} flushcut: the first call has mid-call flushes after {m} steps '
                                             f'and {len(s)} steps; expected one after {cut} steps, and {cut + 1} steps')
                    print(f'CHECK {name} flushcut: the traced first call ({len(tr["structLogs"])} opcodes) does '
                          f'{cut + 1} steps with one mid-call flush, after step {cut}', flush=True)

                def sizes(n, done, cut=cut):
                    return cut + 1 if n == 0 else 1 if n == 1 else 1000
                print(f'GAS {name} flushcut: the arena of a call from step 0 reaches LIMIT after step {cut}; '
                      f'the first call does {cut + 1} steps', flush=True)
                res = stepped(mode, 1, sizes, saved, verify if verify_flush else None)
                res['cut'] = cut
                final(mode, 1, saved)
            elif mode == 'zero':
                begin_seal(1)
                h, r, a = traced_send(drv, run_data(1, 0), names)
                print(summary_line(f'GAS {name} zero (run(id, 0): no step)', a), flush=True)
                res = a
            elif mode == 'evaluate':
                data = sel(f'evaluate(bytes32,uint256,{LABELS_T})') + encode(['bytes32', 'uint256', 'labels'],
                                                                               [cs['entryKey'], arg, labels])
                ans = call(drv, data)
                got = (int.from_bytes(ans[0:32], 'big'), int.from_bytes(ans[32:64], 'big'), int.from_bytes(ans[64:96], 'big'))
                if got != want:
                    raise AssertionError(f'{name} evaluate: {got} against the reference {want}')
                print(f'CHECK {name} evaluate: {got[0]}, {got[1]:#x}, {got[2]} equal the reference', flush=True)
                try:
                    h, r = send(drv, data)
                except Failed as e:
                    if not e.out_of_gas:
                        raise
                    print(f'GAS {name} evaluate: left out, the transaction needs more than --one-gas {TX_GAS} ({e})',
                          flush=True)
                    continue
                res = {'gasUsed': gas_of(r)}
                print(f'GAS {name} evaluate: gasUsed {gas_of(r)}, a step {gas_of(r) / total:.0f}', flush=True)
            else:
                raise SystemExit(f'unknown mode {mode}')
            result['modes'][mode] = res
            print(f'GAS {name} {mode} took {time.time() - t0:.0f} s', flush=True)
            with open(f'{out}/{name}.json', 'w') as fh:
                json.dump(result, fh)
        with open(f'{out}/{name}.json', 'w') as fh:
            json.dump(result, fh)


if __name__ == '__main__':
    main()
