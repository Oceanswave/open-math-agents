"""Compute each residue-class radial period by direct and Poisson-dual Gaussian tails."""
from math import cos, sin, exp, pi, sqrt, isqrt, ceil, fsum
from cmath import exp as cexp
from verify_even_twist_symbols import path

def residue_periods(b, split):
    L=4*b
    t=split*pi/L
    s=pi*pi/(L*L*t)
    # Truncating when either Gaussian is smaller than exp(-80) gives ample
    # headroom for binary64 comparisons at the moduli tested here.
    K=ceil(sqrt(80/s)); N=ceil(80/t)
    primary=[[] for _ in range(b)]
    for x in range(-isqrt(N),isqrt(N)+1):
        if x%4!=1:continue
        for y in range(0,isqrt(N-x*x)+1,2):
            n=x*x+y*y
            primary[n%b].append((1 if y==0 else 2)*x*exp(-t*n)/n)
    # Sum over positive frequencies, using parity of m sin(2 pi m u/L)
    # and cos(2 pi k v/L). Integrating the dual Gaussian gives 1/(L*(m²+k²)).
    Y=range(2*b)
    C=[[cos(2*pi*k*2*v/L) for k in range(K+1)] for v in Y]
    values=[]
    for m in range(1,K+1):
        B=[(1 if k==0 else 2)*(2*m/L)*exp(-s*(m*m+k*k))/(m*m+k*k) for k in range(K+1)]
        values.append([fsum(c*x for c,x in zip(cv,B)) for cv in C])
    for u in range(b):
        x=4*u+1
        S=[sin(2*pi*m*x/L) for m in range(1,K+1)]
        for v in Y:
            primary[(x*x+4*v*v)%b].append(fsum(a*z[v] for a,z in zip(S,values)))
    return list(map(fsum,primary))

def character(values,a):
    b=len(values)
    return sum(v*cexp(2j*pi*((a*r)%b)/b) for r,v in enumerate(values))

def main():
    base=0.92703733865068595921692517359763002310879941176088345
    nclass=0; ntable=0; nhecke=0
    cache={}
    for b in sorted(set(range(1,20))|{24,25,32,33,35,41,51}):
        x=residue_periods(b,0.7); y=residue_periods(b,1.35)
        assert max(abs(u-v) for u,v in zip(x,y))<8e-13,(b,x,y)
        assert abs(fsum(x)-base)<3e-13
        cache[b]=x;nclass+=b
        for a in range(b):
            z=character(x,a)
            assert abs(2*z.real-base*path(a,b))<6e-12,(a,b,z,path(a,b))
            ntable+=1
    for p,ap in [(3,0),(5,2),(7,0),(11,0),(13,-6),(17,2)]:
        for b in cache:
            if p*b not in cache:continue
            for a in range(b):
                lhs=sum(character(cache[b*p],a+j*b) for j in range(p))+character(cache[b],p*a)
                assert abs(lhs-ap*character(cache[b],a))<7e-12,(p,b,a)
                nhecke+=1
    print(nclass,'residue-class periods from two Gaussian split points;',ntable,'reflected table comparisons;',nhecke,'Hecke relations. All numerical checks passed.')
if __name__=='__main__':main()
