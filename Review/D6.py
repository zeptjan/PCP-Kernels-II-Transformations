"""Figure 3, left, of Bai, Fujita and Zhang (arXiv:1704.08455, p. 6).
Transcribed by hand, verified here directly. Python 3 without -O.
"""
from itertools import combinations
V = 'x1 y1 x2 y2 x3 y3'.split()
arcs = {'solid':'x1y1 y1x2 y2x1','dotted':'x2y2 y2x3 y3x2','dashed':'x3y3 y3x1 y1x3'}
E = {(s[:2],s[2:]):c for c,group in arcs.items() for s in group.split()}
assert len(E)==9 and all(u[0]!=v[0] and (v,u) not in E for u,v in E)
print('Outgoing colours')
for v in V: print(v,sorted(c for (x,y),c in E.items() if x==v))
def subs(S):
    for n in range(len(S)+1):
        yield from map(set,combinations(S,n))
def kernels(S):
    R = {u:set() for u in S}
    def visit(path,prev):
        for (u,v),c in E.items():
            if u==path[-1] and v in S and v not in path and c!=prev:
                R[path[0]].add(v)
                visit(path+[v],c)
    for u in S: visit([u],None)
    if len(S)==6:
        for u in V: print(u,'reaches',sorted(R[u]))
    return [sorted(K) for K in subs(sorted(S)) if all(bool(K&R[u])==(u not in K) for u in S)]
bad=[sorted(S) for S in subs(V) if not kernels(S)]
print('Kernel-free induced vertex sets:',bad)
assert bad==[sorted(V)]
