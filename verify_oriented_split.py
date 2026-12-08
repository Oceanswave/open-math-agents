"""Exact orbit replay on the five candidate parents and on all rational test triples."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from verify_arithmetic_split import direct,cell

def test():
    exits=[]
    for n,i in [(5,13),(9,215),(10,430),(14,6887),(16,27549)]:
        a,b,c,d=cell(n,i)
        L=max(Q(5,12),Q(i,1<<n),Q(a,b))
        R=min(Q(3,7),Q(i+1,1<<n),Q(c,d))
        z=Q(2*i+1,2<<n)
        assert direct(L)<=L<z<R<=direct(R)
        t=z
        for k in range(3):
            if not L<=t<=R:
                exits.append(k)
                break
            t=direct(t)
    assert exits==[2,1,1,1,1]
    # The slopes alternate across each interior fixed point. These exact rational
    # orbits check both directions and include intervals containing one or two roots.
    nodes=[Q(t,16) for t in (0,1,4,7,8,9,12,15,16)]
    def fn(t):
        j=min(7,int(8*t))
        return nodes[j]+(8*t-j)*(nodes[j+1]-nodes[j])
    grid=[Q(i,32) for i in range(33)]
    roots=[Q(i,4) for i in range(5)]
    paths={x:[x] for x in grid}
    for orbit in paths.values():
        for _ in range(48):orbit.append(fn(orbit[-1]))
    total=positive=last=0
    for L,z,R in combinations_with_replacement(grid,3):
        if z in roots:continue
        actual=any(L<=x<z for x in roots) and any(z<x<=R for x in roots)
        bad=None
        for n,(l,w,r) in enumerate(zip(paths[L],paths[z],paths[R])):
            both=L<=w<=R and l<=z<=r
            orient=(l<=z and w<=R) if z<fn(z) else (L<=w and z<=r)
            assert both==orient
            if not both:
                bad=n
                break
        assert (bad is None)==actual
        last=max(last,bad or 0)
        total+=1
        positive+=int(actual)
    print(f'Five Minkowski exit times {exits}. All {total:,} nonfixed-separator triples on the piecewise-linear grid agree with their known roots, including {positive:,} positive cases. Latest negative witness at iteration {last}.')
if __name__=='__main__':test()
