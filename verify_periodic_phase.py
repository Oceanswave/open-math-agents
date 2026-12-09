"""Independently reconstruct the rational phase intervals from integer congruences."""
from fractions import Fraction as Q
from math import gcd
from explore_primitive_history import candidates,cylinder,ancestor_fail

def main():
    hits=sorted(candidates(100000))
    assert len(hits)==13 and hits[0]==(36133,3685,30)
    max_age=0
    for r,e,k in hits:
        idx=e*pow(r,-1,1<<41)%(1<<41)
        i=(idx-1)//2
        lo,hi=Q(0),Q(1)
        for j in reversed(range(40)):
            if i>>j&1:lo,hi=lo/(1+lo),hi/(1+hi)
            else:lo,hi=1/(2-lo),1/(2-hi)
        assert (lo,hi)==cylinder(r,e,40)[:2]
        fail=ancestor_fail(r,e,k,depth=24)
        assert fail is not None
        if isinstance(fail,tuple):max_age=max(max_age,fail[0])
    cycles=0
    for r in range(1,401,2):
        for c in range(r):
            d=c
            for n in range(1,r+1):
                d=(d+(d%2)*r)//2
                assert d<r and ((1<<n)*d-c)%r==0
                if d==c:break
            else:raise AssertionError((r,c))
            cycles+=1
    print(f'Excluded all {len(hits)} integer candidates through odd part 100000; deepest ancestor needed {max_age}. Independently reconstructed 40 binary digits in each case and replayed {cycles} cyclic phases.')
if __name__=='__main__':main()
