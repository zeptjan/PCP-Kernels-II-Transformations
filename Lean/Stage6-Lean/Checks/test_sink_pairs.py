"""Run with Python 3.10+ alongside check_stage6.py and both Stage 6 JSON files."""
from itertools import product, permutations
from pathlib import Path
import json
from check_stage6 import check

def count(n, arcs):
    return check(dict(n=n,arcs=arcs))['kernels']

def compare(n, arcs, sinks, colours):
    # Test the sum rule by computing both sides separately.
    paired = list(arcs)
    for i, (v,c) in enumerate(zip(sinks,colours)):
        paired.extend([[v,n+i,c],[n+i,v,(c+1)%3]])
    actual = check(dict(n=n+len(sinks),arcs=paired))
    terms = []
    for swap in product([False, True], repeat=len(sinks)):
        banned = {(v,c) for v,c,b in zip(sinks,colours,swap) if b}
        filtered = [a for a in arcs if tuple(a[1:]) not in banned]
        terms.append(count(n,filtered))
    if actual['kernels'] != sum(terms):
        raise AssertionError((n,arcs,sinks,colours,terms,actual))
    return terms, actual

if __name__ == '__main__':
    cases = graphs = 0
    for n in range(1,4):
        slots = list(permutations(range(n),2))
        for labels in product([-1,0,1,2],repeat=len(slots)):
            arcs = [[x,y,c] for (x,y),c in zip(slots,labels) if c>=0]
            sinks = sorted(set(range(n))-{a[0] for a in arcs})
            if not sinks:
                continue
            graphs += 1
            for colours in product(range(3),repeat=len(sinks)):
                compare(n,arcs,sinks,colours)
                cases += 1
    print(graphs,'graphs with sinks,',cases,'assignments tested')
    for n,size in [(8,9),(10,14)]:
        original=json.loads(Path(__file__).with_name(f'Stage6-{size}-vertices.json').read_text())
        arcs = [a for a in original['arcs'] if max(a[:2])<n]
        for c in range(3):
            terms, result = compare(n,arcs,[6],[c])
            print(n,'vertices, exit colour',c, 'terms',terms,'kernels',result['examples'])
            if result['sinks'] or result['first_bad_cycle'] is not None:
                raise AssertionError(result)
