"""Bound every sibling secant using rational boxes for six preceding Farey cells."""
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
T=4096
S=16384
DEPTH=6
def row(n):
    r=[(0,1),(1,1)]
    for _ in range(n):
        r=[v for (a,b),(c,d) in zip(r,r[1:]) for v in [(a,b),(a+c,b+d)]]+[r[-1]]
    return r
def ceildiv(x,y):return -((-x)//y)
vertices=row(9)
def shape(i):
    # For s<=1/3 the functional equation gives F(s)/s <= 9/10.
    # Above 1/3 use the right ordinate with the left spatial endpoint.
    return max([ceildiv(9*S,10)]+[
        ceildiv(S*(j+1)*((b-a)*T+a*(i+1)),512*a*T)
        for j,(a,b) in enumerate(vertices[:-1]) if 3*a>=b])
def certify(i,g=None):
    if g is None:g=shape(i)
    la,ua,lb,ub=i,i+1,T-i-1,T-i
    # All caps are lower bounds on 5*T^2 times normalized area or height.
    caps=[(5*T*(T-i-1),0,'area'),(2*T*T,0,'height')]
    for k in range(1,DEPTH+1):
        caps.extend([(5*(2**k)*la*lb,k,'area'),(2*(2**k)*max(la,lb)**2,k,'height')])
        la,ua,lb,ub=max(0,la-ub,lb-ua),max(ua-lb,ub-la),min(la,lb),min(ua,ub)
    cap,k,kind=max(caps)
    return Q(5*T*T*g,S*cap),k,kind
def main():
    results=[certify(i) for i in range(T)]
    u,i=max((h,i) for i,(h,_,_) in enumerate(results))
    print('largest slope upper bound',u, float(u),'at orientation bin',i,'of',T)
    print('winning ancestor depth and inequality counts',sorted(Counter((k,c) for h,k,c in results).items()))
    print('strict upper bound',u<Q(199,100))
    assert u<Q(199,100)
    groups=[shape(64*k+63) for k in range(64)]
    formal=[certify(i,groups[i//64])[0] for i in range(T)]
    largest=max(formal)
    assert largest<Q(199,100)
    print('64 orientation groups as in Lean',largest,float(largest))
    from verify_rational_secant_covers import check
    for n,m in [(0,0),(4,37),(16,4096),(64,4096),(128,8192)]:
        print('slope two',n,m,*check(Q(2),n,m))
    print('certificate digest',sha256(''.join(f'{h} {k} {c}\n' for h,k,c in results).encode()).hexdigest())
if __name__=='__main__':main()
