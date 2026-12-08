"""Compare exact quadratic, Farey word and trace tests using integers."""
from itertools import product
from fractions import Fraction


def word(a,m):
    return tuple((i+1)*a//m==i*a//m for i in range(m))


def matrix(w):
    a,b,c,d=1,0,0,1
    for bit in w:
        if bit:
            a,b=a+c,b+d
        else:
            c,d=a+c,b+d
    return a,b,c,d


def trace(w):
    a,b,c,d=matrix(w)
    return a+d


def strict(A,B,C):
    return A>=0 and C>=0 and ((B>=0 and A+B+C>0) or B*B<4*A*C)


def interior_positive(A,B,C):
    # Minimize on the open line segment u+v=1, including endpoint limits.
    if min(A,C)<0 or (A,B,C)==(0,0,0):
        return False
    a,b=A-B+C,B-2*A
    if a>0 and 0 < -b < 2*a:
        return Fraction(A)-Fraction(b*b,4*a)>0
    return True


def polar(b,d,M,future):
    def f(u,v):
        return ((2*b+d)*u+(b+d)*v)*((b+d)*u+(b+2*d)*v)-4*M*(u*u+3*u*v+v*v)
    a,e,c,h=future
    A,C=f(a,e),f(c,h)
    return A,f(a+c,e+h)-A-C,C


def run():
    tree=[(1,1,0,1)]
    farey=0
    while tree:
        a,m,b,n=tree.pop()
        if m+n>64:
            continue
        A,B,W=word(a,m),word(b,n),word(a+b,m+n)
        assert W==B+A and W[1:-1]==W[1:-1][::-1]
        z=trace(W)
        assert trace(B+W)==trace(B)*z-trace(A)
        assert trace(W+A)==trace(A)*z-trace(B)
        assert trace((True,)+W[1:-1]+(False,))==trace((False,)+W[1:-1]+(True,))
        tree.extend([(a,m,a+b,m+n),(a+b,m+n,b,n)])
        farey+=1
    futures=[matrix(w) for k in range(6) for w in product((False,True),repeat=k)]
    tests=certs=interiors=0
    for n in range(11):
        for bits in product((False,True),repeat=n):
            a,b,c,d=matrix(bits)
            for w in futures:
                q=polar(a+b,c+d,1<<n,w)
                for s in (-1,1):
                    A,B,C=(s*i for i in q)
                    result=strict(A,B,C)
                    assert result==interior_positive(A,B,C)
                    tests+=1
                    certs+=result
                    interiors+=result and B<0
    # Exercise zero axes, an interior double root, and negative middle coefficients.
    edge_cases=0
    for A,B,C in product(range(-7,8),repeat=3):
        assert strict(A,B,C)==interior_positive(A,B,C)
        edge_cases+=1
    print('Farey brackets',farey,'signed cell tests',tests,'strict exclusions',certs,
          'certified with negative mixed coefficient',interiors,'extra forms',edge_cases)
    return farey,tests,certs,interiors,edge_cases


if __name__=='__main__':
    run()

