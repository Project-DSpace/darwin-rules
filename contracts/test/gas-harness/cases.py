#!/usr/bin/env python3
"""Writes case files for harness.py, one JSON file for each case.

  cases.py fixtures <out dir> <rules binary> <cases.txt> <book>...
  cases.py pick <out dir> <cases file>:<parts>[:<steps>]...
  cases.py prefix <out dir> <rules binary> <cases file>:<parts>...

A case file holds: name, entryKey, argument (decimal), labels (the five run
labels: cell, end, record, zero, succ, as label hashes), parts (a list of
parts, each three label hashes), groups (hex, in the order in which they
must be stored), and steps, status (3 Value, 4 Stuck) and result (the label
hash of a Value, else 32 zero bytes) of a run of the reference evaluator.

fixtures  Reads a cases file in the form of fixtures/eval/cases.txt and
          writes one case file for each of its lines. The forms are encoded
          from the books with `rules encode`, and each case is run with
          `rules eval`. When the line gives a status, a result or a step
          count, the reference evaluator must give the same, or the script
          stops.
pick      Reads a cases file of many cases with these members: `rule` (a
          name), `entryKey`, `groups` (hex) and `cases`, each with `parts`
          (a flat list of label hashes, three for each part), `argument`,
          `labels`, `steps`, `status` and `result`. For each argument
          <parts>, it takes the case with that number of parts (with
          <steps>, the case with that step count; else the case with the most
          steps) and writes <out dir>/<rule>-<parts>p.json.
prefix    As pick, but it takes the case with the most parts, keeps its first
          <parts> parts, and runs the result with `rules eval` for its
          steps, status and result. Use it for a size that the cases file
          does not hold.

<rules binary> is the `rules` program of crates/sender.
"""
import json
import os
import subprocess
import sys
import tempfile

STATUS = {'Value': 3, 'Stuck': 4}
ZERO = '0x' + '00' * 32


def keccak_text(s):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from harness import keccak  # noqa: E402
    return '0x' + keccak(s.encode()).hex()


def reference(rules, form, argument, labels, parts):
    """Runs the reference evaluator on a form (a form file's JSON) and
    returns (status, result, steps)."""
    with tempfile.TemporaryDirectory() as d:
        ff = os.path.join(d, 'form.json')
        with open(ff, 'w') as fh:
            json.dump(form, fh)
        pf = os.path.join(d, 'parts.txt')
        with open(pf, 'w') as fh:
            for p in parts:
                fh.write(' '.join(p) + '\n')
        cmd = [rules, 'eval', ff, '--argument', str(argument), '--cell', labels[0], '--end', labels[1],
               '--record', labels[2], '--zero', labels[3], '--succ', labels[4], '--parts', pf, '--steps', 'all']
        out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
    got = {}
    for line in out.splitlines():
        k, _, v = line.partition(' ')
        got[k] = v.strip()
    if 'not finished' in out or 'status' not in got:
        raise SystemExit(f'the reference evaluator did not finish: {out}')
    status = STATUS[got['status']]
    result = got['result'] if status == 3 else ZERO
    return status, result, int(got['steps'])


def argument_of(text):
    if text.startswith('2^'):
        k, _, minus = text[2:].partition('-')
        return (1 << int(k)) - (int(minus) if minus else 0)
    if text.startswith('0x'):
        return int(text, 16)
    return int(text)


def fixtures(out, rules, cases_txt, books):
    forms = {}
    labels = None
    n = 0
    for line in open(cases_txt):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        f = line.split()
        if f[0] == 'labels':
            labels = [keccak_text(x) for x in f[1:6]]
            continue
        name, entry, arg, parts_text, status, result, steps = f[:7]
        if entry not in forms:
            text = subprocess.run([rules, 'encode', *books, '--entry', entry], check=True, capture_output=True,
                                  text=True).stdout
            forms[entry] = json.loads(text)
        form = forms[entry]
        parts = []
        if parts_text != '-':
            for item in parts_text.split(','):
                times, _, part = item.rpartition('*')
                p = [keccak_text(x) for x in part.split('/')]
                parts += [p] * (int(times) if times else 1)
        argument = argument_of(arg)
        got = reference(rules, form, argument, labels, parts)
        want_status = STATUS[status]
        want_result = keccak_text(result) if result != '-' else ZERO
        if got[0] != want_status or (want_status == 3 and got[1] != want_result) or (steps != '-' and got[2] != int(steps)):
            raise SystemExit(f'{name}: the reference evaluator gives {got}, the cases file {status} {result} {steps}')
        rec = {'name': f'fixture-{name}', 'entryKey': form['entry'], 'argument': str(argument), 'labels': labels,
               'parts': parts, 'groups': [g['bytes'] for g in form['groups']], 'steps': got[2], 'status': got[0],
               'result': got[1]}
        with open(os.path.join(out, f'fixture-{name}.json'), 'w') as fh:
            json.dump(rec, fh)
        n += 1
        print(f'CASE fixture-{name}: {entry}, {len(parts)} parts, status {got[0]}, {got[2]} steps')
    print(f'CASES {n} fixture cases written')


def load(path):
    return json.load(open(path))


def pick(out, args):
    for arg in args:
        bits = arg.split(':')
        d = load(bits[0])
        n = int(bits[1])
        cs = [c for c in d['cases'] if len(c['parts']) // 3 == n]
        if len(bits) > 2:
            cs = [c for c in cs if c['steps'] == int(bits[2])]
        if not cs:
            raise SystemExit(f'{arg}: no case with {n} parts')
        c = max(cs, key=lambda c: c['steps'])
        flat = c['parts']
        write(out, d, c, [flat[i:i + 3] for i in range(0, len(flat), 3)], c['steps'], c['status'], c['result'], n)


def prefix(out, rules, args):
    for arg in args:
        path, n = arg.split(':')
        n = int(n)
        d = load(path)
        c = max(d['cases'], key=lambda c: len(c['parts']))
        flat = c['parts']
        if len(flat) // 3 < n:
            raise SystemExit(f'{arg}: the largest case has {len(flat) // 3} parts')
        parts = [flat[i:i + 3] for i in range(0, 3 * n, 3)]
        form = {'entry': d['entryKey'], 'groups': [{'bytes': g} for g in d['groups']]}
        status, result, steps = reference(rules, form, int(c['argument']), c['labels'], parts)
        write(out, d, c, parts, steps, status, result, n, f'the first {n} parts of a case of {len(flat) // 3}')


def write(out, d, c, parts, steps, status, result, n, note=None):
    name = f'{d["rule"]}-{n}p'
    rec = {'name': name, 'entryKey': d['entryKey'], 'argument': str(c['argument']), 'labels': c['labels'],
           'parts': parts, 'groups': d['groups'], 'steps': steps, 'status': status, 'result': result}
    with open(os.path.join(out, f'{name}.json'), 'w') as fh:
        json.dump(rec, fh)
    print(f'CASE {name}: {n} parts, status {status}, {steps} steps, {len(d["groups"])} groups' +
          (f' ({note})' if note else ''))


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    cmd, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    if cmd == 'fixtures':
        fixtures(out, sys.argv[3], sys.argv[4], sys.argv[5:])
    elif cmd == 'pick':
        pick(out, sys.argv[3:])
    elif cmd == 'prefix':
        prefix(out, sys.argv[3], sys.argv[4:])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
