"""Direct independent-set check of the supplement's reduction for h=3.
Use no recurrence, path count formula or Lean results to select subsets.
"""
from itertools import combinations
from collections import Counter
from combined import walks, sets
from reconstruct import paths

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def independent_sets(blocks):
    vs = sorted(set.union(*blocks))
    pairs = {frozenset(p) for b in blocks for p in combinations(b,2)}
    def edge(x,y):
        return frozenset((x,y)) in pairs
    for mask in range(1 << len(vs)):
        s = frozenset(v for i,v in enumerate(vs) if mask & (1 << i))
        if any(edge(x,y) for x,y in combinations(s,2)):
            continue
        if all(x in s or any(edge(x,y) for y in s) for x in vs):
            yield s


def check():
    graph = {(0,5):0,(1,8):0,(3,2):0,(7,3):0,(9,0):0,(6,10):0,
             (0,4):1,(0,7):1,(3,1):1,(5,3):1,(10,5):1,
             (2,5):2,(3,0):2,(4,9):2,(8,3):2,(5,6):2}
    v,c = 6,0
    blocks = [{5,6,10}]
    print("k triangles max_independent paths maximum_size number_largest")
    for k in range(7):
        edited = graph | {(3,1):3}
        mis = set(independent_sets(blocks))
        for g in (graph,edited):
            assert mis == sets({(x,y) for x,y in walks(g) if x!=y})
        predicted = {s | {j} for s in mis if 5 not in s for j in (1,8)}
        assert predicted == sets(paths(edited))
        sizes = Counter(map(len,predicted))
        assert sizes[k+2] == 4 and max(sizes) == k+2
        print(k,k+1,len(mis),len(predicted),max(sizes),sizes[max(sizes)])
        x,y = 11+2*k,12+2*k
        graph.update({(v,x):2,(x,y):1-c,(y,v):c})
        blocks.append({v,x,y})
        v,c = x,1-c


if __name__ == '__main__':
    check()
