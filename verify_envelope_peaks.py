"""Check exact maximizers and the two-step slope obstruction with independent finite searches."""
from fractions import Fraction
from itertools import product


def first_down(N,e,q,j):
    high=4*(q.bit_length()-1)+40
    low=2
    def down(i):
        return (e+i*q)*(e+(i+1)*q) <= 1 << (N+2+i+j)
    assert down(high)
    while low < high:
        mid=(low+high)//2
        if down(mid):
            high=mid
        else:
            low=mid+1
    return low


def bound(N,e,q,i,j):
    return Fraction(1,q*(e+i*q))-Fraction(1,1 << (N+1+i+j))


def run():
    cases=0
    for N in range(2,20):
        M=1<<N
        for e in (1,2,5,9,17,33,71,131):
            for d in (1,3,8,22,55,143,301):
                if e*d<M:
                    continue
                q=e+d
                p,t=[first_down(N,e,q,j) for j in (0,1)]
                assert t<=p and (t<5 or p<=t+2)
                v=bound(N,e,q,p,0)
                upper=max(bound(N,e,q,i,1) for i in (0,1,t))
                cap=4*(q.bit_length()-1)+40
                assert max(bound(N,e,q,i,0) for i in range(1,cap+5))==v
                assert max(bound(N,e,q,i,1) for i in range(cap+5))==upper
                assert bound(N,e,q,t,1)<=v+Fraction(1,(e+t*q)*(e+(t+1)*q))
                for i in (0,1,p,t):
                    assert bound(N,e,q,i,1)-bound(N,e,q,i+1,0)==Fraction(1,(e+i*q)*(e+(i+1)*q))
                cases+=1
    triples=0
    for b,d in product(range(1,31),repeat=2):
        for word in product((0,1),repeat=2):
            u,v=b,d
            slopes=[Fraction(u*v)]
            for k,bit in enumerate(word,1):
                if bit:
                    u+=v
                else:
                    v+=u
                slopes.append(Fraction(u*v,1<<k))
            assert 9*max(slopes)>10*min(slopes)
            triples+=1
    print(f'{cases} exact rational optimizations and {triples} two-generation slope comparisons.')


if __name__=='__main__':
    run()

