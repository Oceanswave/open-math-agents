"""Compare direct elliptic point counts with the normalized Gaussian coordinates."""
from math import isqrt
from verify_arithmetic_curve_coefficients import coefficients,sieve

def mul(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,a*d+b*c)
def power(z,k):
    v=(1,0)
    for _ in range(k):v=mul(v,z)
    return v

def main():
    N=16384
    coeff=coefficients(N)
    primes,_=sieve(N)
    split=powers=0
    for p in primes:
        if p%4!=1:continue
        reps=set()
        for x in range(-isqrt(p),isqrt(p)+1):
            rem=p-x*x
            y=isqrt(rem)
            if x%4==1 and y*y==rem:reps.add((x,y))
        assert len(reps)==1
        x,y=reps.pop()
        assert 2*x==coeff[p] and (coeff[p]-2)%8==0
        neg={a for a in range(p) if pow(a*(1-a*a)%p,(p-1)//2,p)==p-1}
        assert len(neg)%4==0
        for a in neg:
            inv=pow(a,-1,p)
            orbit={a,(-a)%p,inv,(-inv)%p}
            assert len(orbit)==4 and orbit<=neg
        split+=1
        n=p;k=1
        while n<=N:
            terms=[mul(power((x,y),j),power((x,-y),k-j)) for j in range(k+1)]
            assert (sum(z[0] for z in terms),sum(z[1] for z in terms))==(coeff[n],0)
            n*=p;k+=1;powers+=1
    sums=[0]*(N+1)
    B=isqrt(N)
    for x in range(-B,B+1):
        if x%4!=1:continue
        for y in range(-B,B+1):
            n=x*x+y*y
            if y%2==0 and n<=N:sums[n]+=x
    assert sums==coeff
    print(f'Checked {split} split primes and their quartets, {powers} split-prime powers, and {N+1} Gaussian lattice sums against elliptic point counts and Euler products.')
if __name__=='__main__':main()
