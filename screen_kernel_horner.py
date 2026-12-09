"""Replay the lower-only certificate with elementary bounds for the damping factor."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
rows=json.loads((p/'even-twist-symbols.json').read_text())['twists']
def rounded(x):return -((-x.numerator)//x.denominator)
def bounds(b):
    S=10**9
    return S,int((1-F(31416,40000*b))*S),rounded(S/(1+F(31415,40000*b)))
def compute(rows):
    from verify_even_twist_symbols import ch
    N=20*max(b for b,_,_ in rows)
    spf=list(range(N+1))
    for a in range(2,isqrt(N)+1):
        if spf[a]==a:
            for n in range(a*a,N+1,a):
                if spf[n]==n:spf[n]=a
    coeff=[0]*(N+1);coeff[1]=1
    for n in range(3,N,2):
        q=spf[n]
        if n==q and q%4==1:
            i=next(i for i in range(1,isqrt(q)+1,2) if isqrt(q-i*i)**2==q-i*i)
            coeff[q]=2*(i if i%4==1 else -i)
        elif n!=q:
            j=n//q
            coeff[n]=coeff[q]*coeff[j]-(q*coeff[j//q] if j%q==0 else 0)
    for b,q,_ in rows:
        S,lo,hi=bounds(b);v=0
        char=[ch(a,q)*(1 if b==q else ch(a,b//q)) for a in range(b)]
        for n in reversed(range(20*b)):
            v=2*coeff[n]*char[n%b]*S//max(1,n)+v*(lo if v>=0 else hi)//S
        assert 2*S*S<v*(3000000*(S-hi)),(b,v)
        yield b,S,lo,hi,v
if __name__=='__main__':
    z=list(compute(rows));m=min(z,key=lambda r:F(r[-1],r[1])-F(2*r[1],3000000*(r[1]-r[3])))
    print(len(z),'positive lower bounds at cutoff 20b; weakest case',m[0])
    print('minimum lower bound',float(F(m[-1],m[1])-F(2*m[1],3000000*(m[1]-m[3]))))
    print('first rows',z[:3])
    print('integer table digest',hashlib.sha256(''.join(' '.join(map(str,u))+'\n' for u in z).encode()).hexdigest())
