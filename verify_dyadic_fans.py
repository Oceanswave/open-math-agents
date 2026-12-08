"""Cross-check each localized dyadic fan with its two rational endpoints and signed residual."""
from fractions import Fraction

def question(p,q):
    """Subtractive Euclidean branches grouped into their runs."""
    J=N=0
    while 0<p<q:
        if 2*p<=q:
            t=(q-p)//p
            q-=t*p
            J <<= t
        else:
            d=q-p
            t=(p-1)//d
            p-=t*d
            q-=t*d
            J=((J+1)<<t)-1
        N+=t
    return J+int(p!=0),N

def cell(n,j):
    a,b,c,d=0,1,1,1
    for pos in range(n-1,-1,-1):
        if (j>>pos)&1:
            a,b=a+c,b+d
        else:
            c,d=a+c,b+d
    return a,b,c,d

def trial(n,j):
    Q=1<<n
    a,b,c,d=cell(n-1,j//2)
    u,q=a+c,b+d
    L,R=b+(2*n+3)*q,d+(2*n+3)*q
    E=j*q-Q*u
    direct=(a+(2*n+3)*u)*Q<j*L and j*R<(c+(2*n+3)*u)*Q
    signed=-Q<L*E and R*E<Q
    assert direct==signed and b*u-a*q==q*c-u*d==1
    score=abs(E)*(L if E<0 else R)
    assert (score<Q)==signed
    conservative=(2*n+4)*q*abs(E)<Q
    assert not conservative or signed
    if n<=14:
        P,N=question(j,Q)
        assert signed==(8*Q*Q*abs(P*Q-(1<<N)*j)<(1<<N))
        U,M=question(u,q)
        assert U*Q==j*(1<<M)
    return score,Q,u,q

def main():
    count=0
    best=None
    for n in range(1,23):
        Q=1<<n
        low=5*Q//12+1
        high=(3*Q-1)//7
        for j in range(low|1,high+1,2):
            s,den,u,q=trial(n,j)
            assert s>=den
            count+=1
            if best is None or s*best[1]<best[0]*den:
                best=(s,den,n,j,u,q)
    print(f'{count:,} localized dyadic centers through depth 22. Least normalized score {Fraction(*best[:2])} at j={best[3]}, n={best[2]}, inverse vertex {best[4]}/{best[5]}.')

if __name__=='__main__':
    main()

