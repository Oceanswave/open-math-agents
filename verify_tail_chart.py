"""Verify terminal arithmetic and positive-locus identities for the Farey chart."""
from pathlib import Path
from verify_rational_jumps import lean_cell

def verify():
    a,b,c,d,j,m=lean_cell(Path(__file__).with_name('GapJump2000005.lean'))
    l,r=m*a-j*b,m*c-j*d
    assert 0<l<b and 0<r<d and b*c-a*d==1
    assert b*r-d*l==m==1<<2000005
    assert min(b,d)**2>m*(1<<286566)
    assert 27549*b<65536*a and 65536*c<27550*d
    # Exact secants at barycentric weights (1-u/h,u/h) and (1-v/k,v/k).
    for u,h,v,k in [(0,1,1,1),(1,3,7,13),(4,7,11,12)]:
        n1=(h-u)*l+u*r;d1=(h-u)*b+u*d
        n2=(k-v)*l+v*r;d2=(k-v)*b+v*d
        assert n2*d1-n1*d2 == (v*h-u*k)*m
        assert (n2*d1-n1*d2)*(1<<286566)*h*k < (v*h-u*k)*d1*d2
    print('Verified the terminal determinant, normalized slopes, interval endpoints and secant gap.')
if __name__=='__main__':verify()
