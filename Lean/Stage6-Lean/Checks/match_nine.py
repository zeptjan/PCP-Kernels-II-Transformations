"""Confirm Nine.lean's grouped literal cases match the JSON witness."""
from pathlib import Path
import json
import re
from check_stage6 import check

root = Path(__file__).resolve().parent
src = (root.parent/'Nine.lean').read_text(encoding='utf-8')
table = src.split('match i.val, j.val with',1)[1].split('| _,_ => none',1)[0]
arcs = []
for line in table.strip().splitlines():
    cases, colour = line.split('=> some ')
    for pair in cases.strip().split('|')[1:]:
        x,y = map(int, pair.split(','))
        arcs.append([x,y,int(colour)])
data = json.loads((root/'Stage6-9-vertices.json').read_text())
if data['n'] != 9 or sorted(arcs) != sorted(data['arcs']):
    raise ValueError('Lean and JSON arc lists differ')
result = check(data)
if not result['passes']:
    raise ValueError(result)
print('Lean and JSON agree on all', len(arcs), 'arcs.')
print(result['cycles'], 'proper simple directed cycles,', result['subsets'],
      'subsets tested,', result['kernels'], 'kernels.')
