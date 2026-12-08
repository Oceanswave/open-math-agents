"""Independent histograms of exact valuations, including the split prime case."""
from collections import Counter
from math import prod

def A(p,e):
    if not e:
        return 1
    roots = int(e == 1) if p == 2 else 4*int(p % 8 == 1)
    primitive = roots * (p-1) * p**(e-1)
    extra = p**(2*e-2) if e < 4 else p**6 * A(p,e-4)
    return primitive + extra

def direct(p,e):
    q = p**e
    m = p*q
    counts = Counter(pow(x,4,m) for x in range(m))
    return sum(v * sum(counts[(k*q-z)%m] for k in range(1,p)) for z,v in counts.items())

def exact(p,e):
    return p*p*A(p,e) - A(p,e+1)

for p in [2,3,5,7,11,13,17,41]:
    e = 0
    while p**(e+1) <= 100000:
        assert exact(p,e)==direct(p,e),(p,e)
        e += 1
for (p,e),(r,h) in [((2,1),(3,0)),((3,1),(5,0)),((2,2),(17,1))]:
    m = p**(e+1)*r**(h+1)
    hist = Counter(pow(x,4,m) for x in range(m))
    count = sum(va*vb for a,va in hist.items() for b,vb in hist.items()
                if (a+b)%p**e==0 and (a+b)%p**(e+1)!=0 and (a+b)%r**h==0 and (a+b)%r**(h+1)!=0)
    assert count==exact(p,e)*exact(r,h)
factors=[(17,3),(73993169,2),(338837713,2)]
N=427511122**4+1322049209**4
assert N==prod(p**e for p,e in factors)
for p,e in factors:
    assert N%p**e==0 and N%p**(e+1)!=0
    assert exact(p,e)==4*p**e*(p-1)**2
assert prod(exact(p,e) for p,e in factors)==31805349150429329388437364140077993771780340053886402314586954324212973568
print("Exact valuation histograms, composite-modulus checks, and the three-prime minimum profile agree.")

