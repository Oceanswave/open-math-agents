"""Integer checks of the five-bit transition rule, mixed-period growth and score polynomial."""
from fractions import Fraction


def words(b,d,k):
    cells=[(b,d)]
    for _ in range(k):
        cells=[v for x,y in cells for v in ((x,x+y),(x+y,y))]
    return cells


def wide(b,d):
    x,y=max(b,d),min(b,d)
    return 5*x*x>=22*x*y+21*y*y


def main():
    total=stays=opposite=periods=0
    for n in range(11):
        for b,d in words(1,1,n):
            for t,(x,y) in enumerate(words(b,d,5)):
                assert t==31 or (b+d)*x<=(5*b+4*d)*y
                assert t==0 or (b+d)*y<=(4*b+5*d)*x
                for side,(u,v) in enumerate(((x,y+5*x),(x+5*y,y))):
                    total+=1
                    if not wide(b,d) and not wide(u,v):
                        assert t==(0 if side else 31)
                        stays+=1
                    opposite+=t==(0 if side else 31)
    for k in range(2,9):
        B=1<<k
        for t in range(1,B-1):
            a,c=words(1,0,k)[t]
            b,d=words(0,1,k)[t]
            assert a*d-b*c==1 and min(a,b,c,d)>=1
            for j in (0,1,13,27549):
                i=j
                x,y=3,7
                for s in range(9):
                    p=j*(B-1)+t
                    assert B**s*p==i*(B-1)+t
                    assert x+y>=2**s*10
                    periods+=1
                    i=i*B+t
                    x,y=a*x+b*y,c*x+d*y
    tests=wide_cases=0
    for x in range(1,270):
        for y in range(1,270):
            z=Fraction(x*y,x*x+y*y)
            # Cancellation removes the common positive factors in the two exact tests.
            assert (1160*z*z+352*z<=105)==wide(x,y)
            tests+=1
            wide_cases+=wide(x,y)
    print('two-block transitions',total,'narrow at both ends',stays,
          'opposite uniform pairs',opposite,'period identities',periods,
          'score comparisons',tests,'wide denominator pairs',wide_cases)


if __name__=='__main__':
    main()

