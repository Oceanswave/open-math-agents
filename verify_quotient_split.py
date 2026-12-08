"""Replay the quotient formula exactly, including the direction of motion."""
from fractions import Fraction as F
from verify_arithmetic_split import direct


def check():
    tests=0
    for small in range(1,97):
        for gap in range(1,97):
            h,r=divmod(small,gap)
            assert (1<<h)*direct(F(gap,small+gap)) == 1-direct(F(r,gap))/2
            tests+=1
    counts=[0,0,0]
    cells=[(0,1,1,1)]
    for n in range(15):
        den=2<<n
        for i,(a,b,c,d) in enumerate(cells):
            j=2*i+1
            u,v=c*den-d*j,b*j-a*den
            if min(u,v)<=0 or u==v:
                continue
            z=F(j,den)
            if not (F(5,12)<z<F(3,7)):
                continue
            w=direct(z)
            gap=abs(u-v)
            small=min(u,v)
            h,r=divmod(small,gap)
            move=den*abs(w-z)
            assert (1<<h)*move == 1-direct(F(r,gap))/2
            assert (w>z)==(v>u)
            if F(a,b)<=w<=F(c,d):
                endpoint=d if v>u else b
                assert endpoint*move<=small
                k=(small+gap-1)//gap
                assert endpoint<=small*(1<<k)
                counts[1]+=1
            if gap==1:
                assert move == F(1,1<<small)
                counts[2]+=1
            counts[0]+=1
        cells=[cell for a,b,c,d in cells for cell in ((a,b,a+c,b+d),(a+c,b+d,c,d))]
    assert counts[0]>0
    print(f'{tests:,} Euclidean identities. In the seed, {counts[0]} strict interior midpoints, {counts[1]} retained by their Farey parent, {counts[2]} with unit weight difference.')

if __name__=='__main__':
    check()

