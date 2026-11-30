#!/usr/bin/env python3
"""Prints tables from the result files of harness.py.

  report.py <results dir>...

For each case and mode: the transactions, the steps, the gas used in total
and a step, and the largest transaction with its steps. Then, for the cases
whose names differ only in the number of parts at their end (`<name>-<n>p`),
the slope a part of each mode from the smallest number of parts to each
larger one: (gas at n parts - gas at m parts) / (n - m). All figures are
gasUsed of the receipts, begin and seal not included.
"""
import glob
import json
import re
import sys
from collections import defaultdict

ORDER = ['single', 'rows', 'chunk10', 'chunk100', 'chunk1000', 'flushcut', 'one', 'repeat', 'zero', 'evaluate']


def gas(res):
    if res is None:
        return None
    if 'first' in res:
        res = res['second']
    return res.get('gasUsed')


def main():
    cases = {}
    for d in sys.argv[1:]:
        for f in sorted(glob.glob(f'{d}/*.json')):
            r = json.load(open(f))
            cases[r['name']] = r
    print('| Case | Parts | Steps | Mode | Transactions | Gas | Gas a step | Largest transaction (steps) |')
    print('|---|---|---|---|---|---|---|---|')
    for name in sorted(cases, key=lambda n: (re.sub(r'-\d+p$', '', n), cases[n]['parts'])):
        r = cases[name]
        for mode in sorted(r['modes'], key=lambda m: ORDER.index(m) if m in ORDER else 99):
            res = r['modes'][mode]
            g = gas(res)
            if g is None:
                continue
            tx = res.get('transactions', 1)
            big = f'{res["largest"]:,} ({res["largestSteps"]:,})' if 'largestSteps' in res else ''
            print(f'| {name} | {r["parts"]:,} | {r["steps"]:,} | {mode} | {tx:,} | {g:,} | {g / r["steps"]:,.0f} | {big} |')
    groups = defaultdict(list)
    for name, r in cases.items():
        m = re.match(r'(.*)-(\d+)p$', name)
        if m:
            groups[m.group(1)].append(r)
    print()
    print('| Cases | Mode | From parts | To parts | Gas a part (slope) |')
    print('|---|---|---|---|---|')
    for g in sorted(groups):
        rs = sorted(groups[g], key=lambda r: r['parts'])
        if len(rs) < 2:
            continue
        base = rs[0]
        for mode in ORDER:
            g0 = gas(base['modes'].get(mode))
            if g0 is None:
                continue
            for r in rs[1:]:
                g1 = gas(r['modes'].get(mode))
                if g1 is None:
                    continue
                slope = (g1 - g0) / (r['parts'] - base['parts'])
                print(f'| {g} | {mode} | {base["parts"]:,} | {r["parts"]:,} | {slope:,.0f} |')


if __name__ == '__main__':
    main()
