"""Walk stability in the four-colour triangle family. Run with Python 3.10+."""
from combined import walks, sets
from reconstruct import adj, paths, kernelpoly, bysize
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    E={(0,5):0,(1,8):0,(3,2):0,(7,3):0,(9,0):0,(6,10):0,
       (0,4):1,(0,7):1,(3,1):1,(5,3):1,(10,5):1,
       (2,5):2,(3,0):2,(4,9):2,(8,3):2,(5,6):2}
    a,b,v,c=1,2,6,0
    print('k vertices walk_kernels_both edited_path_kernels')
    for k in range(21):
        H=E|{(3,1):3}
        R=walks(E)
        assert R==walks(H)
        V=adj(E)
        W={(x,y) for x,y in R if x!=y}
        assert sum(kernelpoly(V,W).values())==a+b
        if k==0:
            assert sets(W)=={frozenset([x]) for x in (5,6,10)}
        S=paths(H)
        poly=kernelpoly(V,S)
        assert not kernelpoly(V,paths(E))
        assert poly==bysize(3,k) and max(poly)==k+2 and poly[k+2]==4
        assert min(poly)==1+(k+2)//2 and len(S-paths(E))==4
        assert all((x,y) in W for x in (1,8) for y in (6,10))
        if k<=6: assert not sets(W)&sets(S)
        print(k,len(V),a+b,sum(kernelpoly(V,S).values()))
        x,y=11+2*k,12+2*k
        E.update({(v,x):2,(x,y):1-c,(y,v):c})
        a,b,v,c=b,a+b,x,1-c
