from fractions import Fraction as Q
from itertools import accumulate

def main():
    checks=0
    for m in range(9):
        r=Q(m,m+1)
        for n in list(range(1,18))+[(m+1)**2]:
            weights=[(1-r)*r**k for k in range(n-1)]+[r**(n-1)]
            assert sum(weights)==1 and min(weights)>=0
            for phase in range(4):
                a=[Q((-1)**(i+phase)*(1+(3*i+phase)%11),i+1) for i in range(n)]
                S=list(accumulate(a));target=Q(phase,9)
                damp=sum(x*r**k for k,x in enumerate(a))
                assert damp==sum(w*x for w,x in zip(weights,S))
                assert abs(damp-target)<=sum(w*abs(x-target) for w,x in zip(weights,S))
                checks+=1
    cards={p:1+sum((y*y-x**3+4*x)%p==0 for x in range(p) for y in range(p)) for p in [3,5]}
    assert cards=={3:4,5:4}
    assert 16*4*4**3==2**12
    print(f'{checks} exact summation identities and bounds, two finite-field point counts and integral discriminant 4096.')

if __name__=='__main__':main()

