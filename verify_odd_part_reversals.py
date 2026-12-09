"""Replay the odd-denominator exclusions by enumerating dyadic scales first."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm
import verify_full_farey_history as history

def main():
    history.C=F(49,400)
    candidates=[]
    with_common_factor=[]
    bands=[(1089,16384,13971,13973),(2113,4096,13981,13986)]
    for u,m,l,h in bands:
        raw=history.fan(4,False,False,F(l,16384),F(h,16384))
        cuts=[]
        for row in raw:
            scale=lcm(*(F(x).denominator for x in row))
            cuts.append([int(scale*x) for x in row])
        for k in range(32):
            N=1<<k
            lo=isqrt(121*N//100)+1
            hi=min(36133,isqrt((63*N-1)//50))
            for r in range(lo+(lo%2==0),hi+1,2):
                for e in range(39*r//400+1,(41*r-1)//400+1):
                    if (e-u*r)%m or any(A*r*e+B*r*r<C*N for A,B,C in cuts):
                        continue
                    (candidates if gcd(e,r)==1 else with_common_factor).append((k,r,e))
    assert candidates==[(30,36133,3685)] and with_common_factor==[(28,18145,1825)]
    rows=[(0,1),(1,1)]
    modular_checks=0
    for n in range(1,14):
        new=[]
        for a,b in zip(rows,rows[1:]):
            new.extend([a,(a[0]+b[0],a[1]+b[1])])
        rows=new+[rows[-1]]
        for j in range(1,1<<n,2):
            p,q=rows[j]
            t=(q & -q).bit_length()-1
            r=q>>t
            for direction in [-1,1]:
                d=rows[j+direction][1]
                D=direction*(j*q-(1<<n)*p)
                assert (D*d-(1<<n))%q==0
                if n>=t:
                    e=D//(1<<t)
                    assert D==e*(1<<t) and (e-direction*j*r)%(1<<(n-t))==0
                    assert gcd(e,r)==1
                modular_checks+=1
    print(f'Checked both branch tables through odd part 36133 and {modular_checks} signed Farey identities. First coprime sieve survivor has (k,r,e)=(30,36133,3685).')
if __name__=='__main__':main()
