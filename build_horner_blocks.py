"""Certify the integer Horner recurrence in independently reducible blocks."""
from pathlib import Path
import sys
from math import isqrt
from screen_kernel_horner import bounds,rows
from verify_even_twist_symbols import ch
p=Path(__file__).resolve().parent
def make(b,size=64):
    S,lo,hi=bounds(b);N=20*b
    _,q,_=next(r for r in rows if r[0]==b)
    smallest=list(range(N+1))
    for k in range(2,isqrt(N)+1):
        if smallest[k]==k:
            for n in range(k*k,N+1,k):
                if smallest[n]==n:smallest[n]=k
    a=[0]*(N+1);a[1]=1
    for n in range(3,N,2):
        k=smallest[n]
        if k==n and k%4==1:
            x=next(i for i in range(1,isqrt(k)+1,2) if isqrt(k-i*i)**2==k-i*i)
            a[k]=2*(x if x%4==1 else -x)
        if k<n:
            j=n//k;a[n]=a[k]*a[j]-(k*a[j//k] if j%k==0 else 0)
    vals=[0]*(N+1)
    for n in reversed(range(N)):
        v=vals[n+1];chi=ch(n,q)*(1 if q==b else ch(n,b//q))
        vals[n]=2*a[n]*chi*S//max(n,1)+v*(lo if v>=0 else hi)//S
    assert 2*S*S<vals[0]*(3000000*(S-hi))
    name=f'RadialBlock{b}'
    fmt=lambda v:str(v) if v>=0 else '('+str(v)+')'
    sections=[f'import FactoredHornerCheck\nnamespace PowerfulEuclid.CoefficientGrowth.GaussianShells\nopen PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols\nnamespace {name}\n']
    pars=f'(fastNumer {b}) {S} {lo} {hi}'
    sections.append(f'private theorem tail{N}:horner {pars} {N} 0=0:=rfl')
    for j in reversed(range(0,N,size)):
        e=min(j+size,N)
        sections.extend(['set_option maxRecDepth 20000 in','set_option maxHeartbeats 6000000 in',
          f'private theorem step{j}:block {pars} {j} {fmt(vals[e])} {e-j}={fmt(vals[j])}:=by decide +kernel',
          f'private theorem tail{j}:horner {pars} {j} {N-j}={fmt(vals[j])}:=append_certificate (j:={j}) (h:={e-j}) (m:={N-e}) tail{e} step{j}'])
    sq=f'(show Nat.Prime {b} by norm_num).squarefree' if q==b else f'(by norm_num [show {b}={q}*{b//q} by decide,Nat.squarefree_mul (by decide : Nat.Coprime {q} {b//q}),(show Nat.Prime {q} by norm_num).squarefree,(show Nat.Prime {b//q} by norm_num).squarefree])'
    sections+= [f'theorem positive:0<(radialValue (jacChar {b})).re:=by',
      f'  apply certified_positive (k:={b//4}) (S:={S}) (lo:={lo}) (hi:={hi}) (by decide) {sq}',
      '  · decide','  · decide','  · norm_num','  · norm_num',f'  · rw [fastNumer_eq,show 20*{b}={N} by decide,tail0];decide',
      '#print axioms positive',f'end {name}','end PowerfulEuclid.CoefficientGrowth.GaussianShells']
    (p/(name+'.lean')).write_text('\n'.join(sections)+'\n')
if __name__=='__main__':
    for b in map(int,sys.argv[1:]):make(b)
