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

base={('v','w1'):0,('v','w2'):1,('w1','u'):1,('w2','u'):0,('u','v'):2}
x={('x','v'):0,('x','w1'):1,('w1','x'):0}
y={('y','v'):1,('v','y'):0}
six={('v','a'):0,('v','b'):1,('a','c'):1,('b','c'):0,('c','d'):0,
     ('d','e'):1,('e','v'):0,('c','e'):1,('d','a'):0}
eight={('0','3'):0,('0','4'):0,('0','7'):1,('1','3'):2,('2','5'):2,
       ('3','0'):2,('3','1'):1,('3','2'):0,('4','0'):1,('5','3'):1,('5','v'):2,
       ('v','5'):1,('7','5'):0}
cases={'initial with x':base|x,'with x and y':base|x|y,
       'with y only':base|y,'with y, u->v changed to 0':base|y|{('u','v'):0},
       'eight with extra 6->7, v denotes 6':eight|{('v','7'):0},
       'eight with 6->5 removed as well':{p:c for p,c in (eight|{('v','7'):0}).items() if p!=('v','5')},
       'final six as listed':six,'six plus a->v of colour 0':six|{('a','v'):0},
       'six plus a->v of colour 1':six|{('a','v'):1}}
for title,E in cases.items():
    print(title,'in-neighbours of v:',[u for u,w in E if w=='v'])
    for label,D in [('original',E),('two copies',clone(E,2))]:
        strong,bad,ks,R=test(D)
        print(label,'strong',strong,'bad cycles',len(bad),'kernels',ks)
        if E==six:
            print('  bad cycles:',bad)
            print('  reachability:',{k:sorted(v) for k,v in R.items()})
print('Paths witnessing {v} in the final six')
for path in ('acdev','bcev','cev','dev','ev'):
    colours=[six[e] for e in zip(path,path[1:])]
    assert len(path)==len(set(path)) and all(a!=b for a,b in zip(colours,colours[1:]))
    print(' -> '.join(path),colours)

# The same graph with a single colour changed. Check two exact kernel lists.
def sets(E):
    strong,bad,ks,r=test(E)
    return strong,bad,{tuple(k) for k in ks},r
for colour,K,J in [
    (0, {('u',),('v',),('w1',),('y',)}, {('u',),('v1',),('v2',),('w1',),('w2',),('y',)}),
    (2, {('u',),('v',),('w1',),('w2','y')}, {('u',),('v1',),('v2',),('w1',),('w2',)})]:
    E=base|y|{('v','y'):colour}
    s,b,k,r=sets(E)
    ss,bb,j,rr=sets(clone(E,2))
    assert s and ss and not b and bb and k==K and j==J
    print('v->y colour',colour,'A=3 B=1 m=2 output',len(j),'improper output cycles',len(bb))
    if colour==0:
        assert 'w2' not in r['y'] and 'w2' in rr['y']
        p=['y','v1','w1','u','v2','w2']
        print('new reach',p,[clone(E,2)[a] for a in zip(p,p[1:])])
