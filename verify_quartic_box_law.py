from collections import Counter
from fractions import Fraction
from itertools import product


def local_single(H, p):
    a=Counter(pow(x,4,p*p) for x in range(H))
    b=Counter()
    for r,n in a.items():
        b[r%p]+=n
    return sum(n*b[-r%p] for r,n in b.items())-sum(n*a[-r%(p*p)] for r,n in a.items())


def verify():
    margins=0
    for p in [17,41,73,89]:
        M=p*p
        mass=4*p*(p-1)**2
        for H in [1,2,63,M-1,M,M+1,2*M-7,3*M,5*M+47,11*M-1,23*M+2,79*M+17]:
            count=local_single(H,p)
            distance=abs(Fraction(count,H**2)-Fraction(mass,M**2))
            assert distance <= (1+Fraction(M,H))**2-1
            if H%M==0:
                assert count == (H//M)**2*mass
            margins+=1
    # Exact off-period counts from the original fourth powers for two simultaneous primes.
    s=(17,41)
    M=(17*41)**2
    masses={p:4*p*(p-1)**2 for p in s}
    profiles=0
    for H in [19,43,107,289,413]:
        x4=[x**4 for x in range(H)]
        counts=Counter(tuple(v%p==0 and v%(p*p)!=0 for p in s) for a in x4 for b in x4 for v in [a+b])
        for pattern in product((False,True),repeat=2):
            expected=1
            for p,hit in zip(s,pattern):
                expected*=masses[p] if hit else p**4-masses[p]
            assert abs(Fraction(counts[pattern],H**2)-Fraction(expected,M**2)) <= (1+Fraction(M,H))**2-1
            profiles+=1
        assert sum(counts.values())==H**2
    print(f'Checked {margins} single-prime boxes and {profiles} two-prime patterns directly from fourth powers.')


if __name__=='__main__':
    verify()

