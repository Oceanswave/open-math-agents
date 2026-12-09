"""Replay the two-direction row failure criterion by intersecting Farey and binary cells."""
from fractions import Fraction as Q
from verify_row_sweeps import row, near, LazyRow
from verify_arithmetic_split import cell

def keep(a,b,c,d,i,M,L,U):
    return max(L,Q(a,b),Q(i,M))<=min(U,Q(c,d),Q(i+1,M))

def descend(h,L,U):
    layer=[(0,1,1,1,0)]
    M=1
    for _ in range(h):
        following=[]
        for a,b,c,d,i in layer:
            if keep(a,b,c,d,i,M,L,U):
                following.extend([(a,b,a+c,b+d,2*i),(a+c,b+d,c,d,2*i+1)])
        M*=2
        layer=following
    return any(keep(a,b,c,d,i,M,L,U) for a,b,c,d,i in layer)

def brute(V,h,L,U):
    M=1<<h
    return any(max(L,Q(i,M),a)<=min(U,Q(i+1,M),b) for i,(a,b) in enumerate(zip(V,V[1:])))

def main():
    grid=sorted({Q(a,b) for b in range(1,10) for a in range(b+1)})
    interval_checks=direct=linked=halves=0
    for h in range(7):
        V=row(h)
        for L in grid:
            for U in grid:
                failed=not (near(V,U,L,True) or near(V,L,U,False))
                assert failed==descend(h,L,U)==brute(V,h,L,U)
                interval_checks+=1;direct+=failed
    runs=[(n,i) for n in range(7) for i in range(1<<n)]
    runs.extend([(9,215),(10,430),(14,6887),(16,27549)])
    for n,i in runs:
        a,b,c,d=cell(n,i);D=1<<n
        L=max(Q(5,12),Q(i,D),Q(a,b));U=min(Q(3,7),Q(i+1,D),Q(c,d));z=Q(2*i+1,2*D)
        for depth in range(5):
            h=n+depth+1;M=1<<h;V=LazyRow(h)
            for x,y in [(L,z),(z,U)]:
                low=-((-x.numerator*M)//x.denominator);high=y.numerator*M//y.denominator
                assert max(0,high+1-low)<=(1<<depth)+1
                assert descend(h,x,y)==(not (near(V,y,x,True) or near(V,x,y,False)))
                halves+=1
            linked+=1
    print(f'{interval_checks} directed pairs matched both overlap algorithms, {direct} failures; {linked} relative rows, {halves} half-width and row checks.')
if __name__=='__main__':main()
