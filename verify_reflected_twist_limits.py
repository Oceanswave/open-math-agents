"""Check Jacobi primitivity and finite Fourier identities in finite fields containing the required roots."""
from math import isqrt, prod
from pathlib import Path
import json

def factors(n):
    result=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            result.append(p)
            while n%p==0:n//=p
    return result+([n] if n>1 else [])

def modulus_and_root(b,ps):
    q=b+1
    while factors(q)!=[q]:q+=b
    for a in range(2,q):
        w=pow(a,(q-1)//b,q)
        if all(pow(w,b//p,q)!=1 for p in ps):
            assert pow(w,b,q)==1
            return q,w
    raise AssertionError(b)

def check():
    data=json.loads(Path(__file__).with_name('even-twist-symbols.json').read_text())['twists']
    cases=modes=witnesses=packets=0
    for b,_,_ in data:
        ps=factors(b)
        assert b%8==1 and b==prod(ps)
        squares=[{a*a%p for a in range(1,p)} for p in ps]
        chi=[]
        for a in range(b):
            v=1
            for p,res in zip(ps,squares):
                v*=0 if a%p==0 else (1 if a%p in res else -1)
            chi.append(v)
        for p in ps:
            # A kernel element excludes conductor dividing b/p.
            assert any(chi[a]==-1 for a in range(1,b,b//p))
            witnesses+=1
        q,w=modulus_and_root(b,ps)
        roots=[1]
        for _ in range(1,b):roots.append(roots[-1]*w%q)
        G=sum(v*r for v,r in zip(chi,roots))%q
        assert G and G*G%q==b%q
        ks=sorted({0,1,2,3,5,7,14,b//2,b-1,b,b+1,*ps})
        for k in ks:
            total=sum(v*roots[(a*k)%b] for a,v in enumerate(chi))%q
            assert total==chi[k%b]*G%q
            modes+=1
        # Distinct signed coefficients exercise the reflected cusp values. All arithmetic is exact modulo q.
        modes_used=[0,2,3,5,7]
        coeff=[-2,4,-1,7,5]
        acc=0
        for a,v in enumerate(chi):
            if not v:continue
            acc+=v*sum(c*(roots[(n*a)%b]+roots[(-n*a)%b]) for c,n in zip(coeff,modes_used))
        assert acc%q==2*G*sum(c*chi[n%b] for c,n in zip(coeff,modes_used))%q
        packets+=1;cases+=1
    print(f'{cases} Jacobi characters, {witnesses} conductor witnesses, {modes} Fourier modes, {packets} reflected packets verified by exact modular arithmetic.')
if __name__=='__main__':check()
