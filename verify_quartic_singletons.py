from itertools import combinations
from math import gcd

def factors(n):
    out={}
    d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1
            n//=d
        d=3 if d==2 else d+2
    if n>1:out[n]=1
    return out

def increasing(ps,k,lo):
    if not k:return True
    return any(p>lo and increasing(ps,k-1,p) for p in ps)

def verify():
    primes=(17,41,73,89,97,113)
    groups=tuple(combinations(primes,2))
    hist={}
    for x in range(46):
        for y in range(46):
            n=x**4+y**4
            ps=tuple(p for p,e in factors(n).items() if p%8==1 and e==1)
            for p in primes:
                assert (p in ps)==(n%p==0 and n%(p*p)!=0)
            for B in (0,17,73,100):
                for k in range(4):
                    assert (sum(p>B for p in ps)>=k)==increasing(ps,k,B)
            for A in groups:
                for k in (0,1,2):
                    for B in (0,3):
                        if not increasing(ps,k+1,B):
                            assert not any(p in ps for p in A) or not increasing(ps,k,sum(A))
            if x*y and gcd(x,y)==1:
                hist[len(ps)]=hist.get(len(ps),0)+1
    assert max(hist)>=3 and sum(hist.values())==sum(gcd(x,y)==1 for x in range(1,46) for y in range(1,46))
    print('Checked 2,116 quartic sums, 15 sieve sets and finite cardinality equivalences. Primitive histogram:',sorted(hist.items()))
if __name__=='__main__':verify()

