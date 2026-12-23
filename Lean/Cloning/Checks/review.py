"""Independent exhaustive checks of Qwen's explicit graphs. Python 3.10+."""
from itertools import product
from collections import defaultdict

def clone(E,m):
    def reps(x):
        return ['v'+str(i+1) for i in range(m)] if x=='v' else [x]
    return {(s,t):c for (u,v),c in E.items() for s in reps(u) for t in reps(v)}

def test(E, nodes=None):
    V=sorted(set(z for pair in E for z in pair) if nodes is None else nodes)
    adj=defaultdict(list)
    for (u,v),c in E.items(): adj[u].append((v,c))
    R={v:set() for v in V}
    weak={v:set() for v in V}
    bad=[]
    def visit(p,cs,ok):
        s=p[0]
        for v,c in adj[p[-1]]:
            yes=ok and (not cs or c!=cs[-1])
            if v==s and s==min(p) and (not yes or c==cs[0]):
                bad.append((p+[v],cs+[c]))
            if v in p: continue
            weak[s].add(v)
            if yes: R[s].add(v)
            visit(p+[v],cs+[c],yes)
    for x in V:visit([x],[],True)
    ks=[]
    for flags in product((0,1),repeat=len(V)):
        k={x for x,h in zip(V,flags) if h}
        if all((x in k)==R[x].isdisjoint(k) for x in V): ks.append(sorted(k))
    return all(len(weak[x])==len(V)-1 for x in V),bad,ks,R

E={('u','v'):0,('v','w1'):1,('v','w2'):0,('w1','u'):0,
   ('w1','w2'):0,('w2','u'):1,('x','u'):0,('x','w1'):1}
def show(title,F):
    print(title)
    for label,D in [('original',F),('two copies',clone(F,2))]:
        strong,bad,ks,R=test(D)
        print(label, 'strong:',strong,'bad cycles:',len(bad),'kernels:',ks)
        print(' PCP reaches', {x:sorted(r) for x,r in R.items()})
        print(' Bad cycles',bad)
    print()
show('Initial list',E)
F={**E,('w1','u'):1}
show('Change w1 -> u to 1',F)
show('Also add x -> w2 in colour 1 and w2 -> x in colour 0',
     {**F,('x','w2'):1,('w2','x'):0})
show('Interpret x -> w2 as 0 instead, retaining w2 -> x',
     {**F,('x','w2'):0,('w2','x'):0})
show('Two-vertex control',{('u','v'):0,('v','u'):1})
variants=0
for uv,wu,xw,wx,yv in product([0,1],[0,1],[None,0,1],[None,0],[None,0]):
    D={**E,('u','v'):uv,('w1','u'):wu}
    for arc,c in [(('x','w2'),xw),(('w2','x'),wx),(('y','v'),yv)]:
        if c!=None:D[arc]=c
    strong,bad,ks,R=test(D)
    assert bad and ['u'] in ks
    assert ['u'] in test(clone(D,2))[2]
    variants+=1
print(variants, 'interpretations of the edits. Each has a bad cycle and kernel {u} before and after cloning.')
# Test genuinely one-sided examples with branching. In the original graph
# p -> v, v -> q and v -> r, q -> p and r -> p form two triangles.
T={('p','v'):0,('v','q'):1,('v','r'):2,('q','p'):2,('r','p'):1}
for m in (1,2,3,4):
    strong,bad,ks,R=test(clone(T,m))
    assert strong and not bad and len(ks)==3+m
    print('One-sided example, m =',m,'kernels',ks)
