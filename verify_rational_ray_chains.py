from fractions import Fraction as Q
from functools import lru_cache
from verify_central_rays import stops
from verify_row_sweeps import row
from verify_arithmetic_split import cell

@lru_cache(None)
def window(m,j):
    M=1<<m
    if not 0<j<M:return None
    a,b,p,q=cell(m,j-1)
    _,_,c,d=cell(m,j)
    s=stops(M,j,Q(a,b),Q(p,q),Q(c,d))
    if s is None:return None
    z=Q(j,M)
    return z-Q(1,M<<s[0]),z+Q(1,M<<s[1])

def chain(l,u,es):
    for m,j in es:
        w=window(m,j)
        if w is None or not w[0]<=l<=w[1]:return False
        if u<=w[1]:return True
        l=w[1]
    return u<l

def greedy(l,u,es):
    if u<l:return []
    used=[]
    while True:
        eligible=[e for e in es if window(*e)[0]<=l<=window(*e)[1] and e not in used]
        if not eligible:return None
        e=max(eligible,key=lambda e:window(*e)[1])
        used.append(e);l=window(*e)[1]
        if u<=l:return used

def main():
    known=[(5,13,[(6,27),(9,217),(7,55)]),(9,215,[(10,431)]),(10,430,[(11,861)]),(14,6887,[(15,13775)]),(16,27549,[(17,55099)])]
    for n,i,cert in known:
        a,b,c,d=cell(n,i);M=1<<n;z=Q(2*i+1,2*M)
        L=max(Q(5,12),Q(i,M),Q(a,b));U=min(Q(3,7),Q(i+1,M),Q(c,d))
        assert chain(L,z,cert) or chain(z,U,cert)
    gaps=[(m,j) for m in range(1,8) for j in range(1,1<<m) if window(m,j)]
    # Independently merge the closed intervals, including endpoint-only joins.
    merged=[]
    for a,b in sorted(window(*e) for e in gaps):
        if merged and a<=merged[-1][1]:merged[-1]=(merged[-1][0],max(merged[-1][1],b))
        else:merged.append((a,b))
    grid=sorted({Q(i,36) for i in range(37)}|{v for gap in merged for v in gap})
    checked=valid=0
    for l in grid:
        for u in grid:
            cert=greedy(l,u,gaps)
            expected=u<l or any(a<=l and u<=b for a,b in merged)
            assert (cert is not None)==expected
            if cert is not None:assert chain(l,u,cert);valid+=1
            checked+=1
    print(f'{len(gaps)} admissible centers, {checked} rational segments and {valid} verified chains. All five candidate certificates pass.')

if __name__=='__main__':main()

