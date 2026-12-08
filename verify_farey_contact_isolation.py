from fractions import Fraction
from itertools import product
from verify_farey_loop_traces import I,mul,word

def transpose(P):
    a,c,b,d=P
    return a,b,c,d

def coordinate(M):
    a,c,b,d=M
    return Fraction(b+d,a+c)

def residual(M,z):
    a,c,b,d=M
    return c*z*z+(a-d)*z-b

def inner_rays(U,D):
    X,Y=I,I
    for j in range(48):
        X,Y=mul(X,U),mul(Y,D)
        p,q=coordinate(X),coordinate(Y)
        mixed=[(p*t+q*(4-t))/4 for t in (1,2,3)]
        if all(residual(U,t)*residual(D,t)<=0 for t in mixed):
            return mixed
    raise AssertionError('Failed to bracket the two slopes')

def verify():
    nodes,tests,up,down=0,0,0,0
    stack=[(1,5,1,6)]
    labels=list(product((0,1),repeat=4))
    while stack:
        a,m,b,n=stack.pop()
        L,k=m+n,a+b
        if L>120:
            continue
        stack.extend([(a+b,m+n,b,n),(a,m,a+b,m+n)])
        U,D=word(k,L,k,m),word(k,L,k-1,n)
        x,y=U[0]+U[3],D[0]+D[3]
        M=mul(U,D)
        t=M[0]+M[3]
        assert a*n-b*m==1 and min(x,y)>=4 and max(x,y)<=t
        assert x*x+y*y+t*t-x*y*t==5 and t%2==1-L%2
        future=inner_rays(U,D)
        contract=t*t<2**L
        down+=contract
        up+=not contract
        for choices in labels:
            block=I
            width=0
            for label in choices:
                block=mul(block,(D,U)[label])
                width+=(n,m)[label]
            assert width>0
            # Enough shared past to use the finite-context estimate.
            W=I
            for _ in range((6*(L+3)+width-1)//width):
                W=mul(W,block)
            for p,q in ((W[0],W[1]),(W[2],W[3])):
                for future_ray in future:
                    r,s=future_ray.denominator,future_ray.numerator
                    for A in (mul(U,D),mul(D,U)):
                        den=p*r+q*s
                        num=p*(A[0]*r+A[1]*s)+q*(A[2]*r+A[3]*s)
                        assert (den*den*(1<<L)-num*num)*(1 if contract else -1)>0
                        tests+=1
        nodes+=1
    assert up and down
    print(f'Checked {nodes} Farey refinements, {up} expanding and {down} contracting, and {tests} exact finite-past gain comparisons.')

if __name__=='__main__':
    verify()

