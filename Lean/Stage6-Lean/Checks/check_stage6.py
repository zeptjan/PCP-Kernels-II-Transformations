"""Check one explicit graph from JSON. Python 3.10+, standard library only."""
from pathlib import Path
import json
import sys

def check(obj):
    n, arcs = obj['n'], obj['arcs']
    if type(n) is not int or not 1 <= n <= 22:
        raise ValueError('Use 1 to 22 vertices for this small-example checker.')
    if type(arcs) is not list:
        raise ValueError('arcs must be a list of triples')
    adj = [[] for _ in range(n)]
    seen, colours = set(), set()
    for row in arcs:
        if type(row) is not list or len(row) != 3 or any(type(x) is not int for x in row):
            raise ValueError('Expected [source, destination, colour] integers')
        x,y,c = row
        if not (0 <= x < n and 0 <= y < n and x != y and c in (0,1,2)):
            raise ValueError(f'Invalid endpoint, loop or colour in {row}')
        if (x,y) in seen:
            raise ValueError(f'Duplicate ordered pair {x,y}')
        seen.add((x,y))
        colours.add(c)
        adj[x].append((y,c))
    sinks = [x for x in range(n) if not adj[x]]
    reach = [0]*n
    visits = 0
    bad, cycles = None, 0
    def explore(start, path, used, cs, good):
        nonlocal visits, bad, cycles
        visits += 1
        if visits > 2000000:
            raise ValueError('Too many paths to finish. This is inconclusive.')
        u=path[-1]
        for v,c in adj[u]:
            ok = good and (not cs or c != cs[-1])
            if v == start:
                if start == min(path):
                    cycles += 1
                    if bad is None and (not ok or c == cs[0]):
                        bad = (path+[start],cs+[c])
            elif not (used & (1<<v)):
                if ok:
                    reach[start] |= 1<<v
                # Even an improperly coloured prefix can expose a bad cycle.
                explore(start,path+[v],used | (1<<v),cs+[c],ok)
    for u in range(n):
        explore(u,[u],1<<u,[],True)
    def members(mask):
        return [v for v in range(n) if mask & (1<<v)]
    count, examples = 0, []
    for k in range(1<<n):
        # Selected vertices cannot reach K. Every other vertex must reach K.
        if all(bool(k & (1<<i)) != bool(k & reach[i]) for i in range(n)):
            count += 1
            if len(examples)<5:
                examples.append(members(k))
    return dict(vertices=n, arcs=len(arcs), colours=sorted(colours), sinks=sinks,
                outdegrees=list(map(len,adj)), cycles=cycles, first_bad_cycle=bad,
                reaches=[members(m) for m in reach], subsets=1<<n, kernels=count,
                examples=examples, passes=not sinks and bad is None and count==0)

if __name__=='__main__':
    try:
        path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('seed.json')
        result=check(json.loads(path.read_text(encoding='utf-8-sig')))
    except (ValueError, KeyError, OSError, TypeError) as e:
        sys.exit(f'NO VERDICT. {e}')
    print('Vertices',result['vertices'],' Arcs',result['arcs'],' Colours',result['colours'])
    print('Outdegrees in vertex order',result['outdegrees'])
    print('Sinks',result['sinks'])
    print('Directed cycles',result['cycles'])
    print('First bad cycle (vertices, colours)',result['first_bad_cycle'])
    print('Properly coloured simple reaches')
    for i,targets in enumerate(result['reaches']):
        print(i,'->',targets)
    print('Subsets checked',result['subsets'],' Kernels',result['kernels'])
    print('First kernels (up to five)',result['examples'])
    print('PASS. This graph meets the four Stage 6 conditions.' if result['passes']
          else 'FAIL. This graph does not meet the four Stage 6 conditions.')
