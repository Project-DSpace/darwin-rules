#!/usr/bin/env python3
"""Compares the one-step transactions of two harness result folders.

  compare.py <first results dir> <second results dir> <case name>...

The two folders hold the results of the same cases on two builds of the
evaluator. For each case with a `rows` mode in both: the largest one-step
transaction of each with its row, and the mean gasUsed of each row.
"""
import json
import sys
from collections import defaultdict

a, b = sys.argv[1], sys.argv[2]
for name in sys.argv[3:]:
    ra = json.load(open(f'{a}/{name}.json'))['modes'].get('rows')
    rb = json.load(open(f'{b}/{name}.json'))['modes'].get('rows')
    if not ra or not rb:
        print(f'COMPARE {name}: no rows mode in both')
        continue
    pa, pb = ra['perStep'], rb['perStep']
    ia = max(range(len(pa)), key=lambda i: pa[i][1])
    ib = max(range(len(pb)), key=lambda i: pb[i][1])
    print(f'COMPARE {name}: largest one-step transaction: first {pa[ia][1]} (step {ia + 1}, {pa[ia][0]}, new {pa[ia][2]}), '
          f'second {pb[ib][1]} (step {ib + 1}, {pb[ib][0]}, new {pb[ib][2]}); the second at the first\'s step {pb[ia][1]}, '
          f'the first at the second\'s step {pa[ib][1]}')
    rows = defaultdict(lambda: [0, 0, 0, 0])
    for x, y in zip(pa, pb):
        r = rows[x[0]]
        r[0] += 1
        r[1] += x[1]
        r[2] += y[1]
        r[3] = max(r[3], y[1] - x[1])
    for row, (n, ga, gb, worst) in sorted(rows.items(), key=lambda kv: -kv[1][0]):
        print(f'COMPARE {name} row {row}: n {n}, mean first {ga / n:.0f}, second {gb / n:.0f}, '
              f'largest increase of one step {worst}')
    print(f'COMPARE {name}: steps where the second costs more: {sum(1 for x, y in zip(pa, pb) if y[1] > x[1])} of {len(pa)}')
