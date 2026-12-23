"""Run with Python 3. No packages needed. Each row lists vertices then all kernels."""
from itertools import combinations
from collections import Counter

V = "axbyczs"
edges = ("axR","xbB","byB","ycG","czG","zaR","xsR","ysB","zsG")

def subsets(W):
    for n in range(len(W)+1):
        for t in combinations(W,n):
            yield ''.join(t)

def check(W):
    reach = {v:set() for v in W}
    def visit(path,last):
        for u,v,c in edges:
            if u==path[-1] and v in W and v not in path and c!=last:
                reach[path[0]].add(v)
                visit(path+v,c)
    for v in W:
        visit(v,None)
    independent, absorbent = set(), set()
    for choice in subsets(W):
        K = set(choice)
        if all(not reach[x] & K for x in K):
            independent.add(choice)
        if all(reach[x] & K for x in set(W)-K):
            absorbent.add(choice)
    return len(independent),len(absorbent),sorted(independent & absorbent)

print("Full graph (independent incl. empty, absorbent, kernels)",check(V))
hist = Counter()
for W in subsets(V):
    if W and W!=V:
        _,_,ks = check(W)
        hist[len(ks)] += 1
        print(W,*ks)
print("Number of kernels -> number of nonempty proper induced subgraphs",dict(hist))
assert check(V) == (18,45,[])
assert check('')[2] == ['']
assert hist == {1:126}
