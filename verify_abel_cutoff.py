"""Check exact geometric power sums, their square-truncated tails, and the termwise bound."""
from fractions import Fraction as Q
from math import factorial

def closed(k,x):
    numerator=[1,x,x*(1+x),x*(1+4*x+x*x)]
    return numerator[k]/(1-x)**(k+1)

def main():
    terms=series=0
    for m in range(17):
        r=Q(m,m+1)
        N=(m+1)**2
        for k in range(4):
            C=factorial(2*(k+2))
            for n in [N,N+1,N+7,2*N,3*N+1]:
                assert n**(k+2)*r**n<=C
                terms+=1
            for sign in [1,-1]:
                z=sign*r
                whole=closed(k,z)
                prefix=sum((n**k*z**n for n in range(N)),Q(0))
                diff=whole-prefix
                # Differentiate the shifted geometric series, or expand (N+j)^k.
                from math import comb
                shifted=z**N*sum(comb(k,i)*N**(k-i)*closed(i,z) for i in range(k+1))
                assert diff==shifted
                if N>1:assert abs(diff)<=Q(C,N-1)
                else:assert diff==0
                series+=1
    print(f'{terms} exact term estimates and {series} full-series, finite-prefix and shifted-tail identities')

if __name__=='__main__':main()

