"""Check open unit-slope probe covers using the midpoint of each certified displacement."""
from fractions import Fraction as Q
from hashlib import sha256
from verify_rational_secant_covers import bracket,ordinate,L,R

def verify(n,m):
    lo,hi=bracket(n)
    todo=[(L,lo),(hi,R)]
    leaves=[]
    while todo:
        a,b=todo.pop()
        r=(a+b)/2
        yl,yh=ordinate(r)
        assert a<r<b
        radius=Q(1,m+1)
        good=r-a<radius and b-r<radius and ((yl>r and 2*b<r+yl) or (yh<r and r+yh<2*a))
        if good:leaves.append((a,b,r))
        else:
            assert (b-a).denominator.bit_length()<350
            todo.extend([(a,r),(r,b)])
    leaves.sort()
    end=L
    for a,b,r in leaves:
        if end==lo:end=hi
        assert end==a
        yl,yh=ordinate(r)
        for x in (a,b,r):
            assert abs(x-r)<Q(1,m+1) and max(yl-x,x-yh)>abs(x-r)
        end=b
    assert end==R
    return len(leaves),max(r.denominator.bit_length() for _,_,r in leaves),sha256(''.join(f'{a} {b} {r}\n' for a,b,r in leaves).encode()).hexdigest()
if __name__=='__main__':
    for n,m in [(0,0),(4,37),(16,4096),(64,4096),(128,8192),(256,16384)]:
        print(n,m,*verify(n,m))
