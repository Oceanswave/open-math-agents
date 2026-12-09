"""Rebuild the rational separation certificates, endpoint charts and projected fan probes."""
from fractions import Fraction as F
from itertools import product,combinations
c=F(132,1073)
L=F(2085425337960,2443227759287)
H=F(1811052223353,2121779660519)
def side(positive,k):
    if positive:return (H+k)**2,(H+k)**2/2**k,c+L+k
    return -(L+k)**2,-(L+k)**2/2**k,c-H-k
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def incompatible(t):
    x,y,z=t
    scal=[cross(y,z),cross(z,x),cross(x,y)]
    rhs=sum(k*v[2] for k,v in zip(scal,t))
    return (min(scal)>=0 and rhs>0) or (max(scal)<=0 and rhs<0)
# Symbolic Farey coordinates are (constant, angular coefficient, dyadic offset).
a=(1,-1,F(-1));b=(0,1,F(1))
def mid(a,b):return a[0]+b[0],a[1]+b[1],(a[2]+b[2])/2
for bit in '100001111':
    m=mid(a,b)
    if bit=='0':b=m
    else:a=m
d,h,j=mid(a,b)
assert (d,h,j)==(21,5,F(31,512))
S=[d+h*L,d+h*H]
for x,y,z,w in product([False,True],repeat=4):
    s=1 if w else -1
    rows=[side(x,0),side(y,6),(-(1-H)**2,(1-L)**2,1-H+c) if z else ((1-L)**2,-(1-H)**2,c-(1-L)),
          (max(s*v*v for v in S),max(s*j*v*v for v in S),c+min(s*h*v for v in S)),
          (1,0,F(49,400)),(-1,0,-F(1,8)),(0,1,F(121,100)),(0,-1,-F(63,50))]
    assert any(incompatible(t) for t in combinations(rows,3))
# Compute F(u) from the subtractive Euclidean algorithm, without looking up a mesh vertex.
def image(u):
    p,q=u.numerator,u.denominator
    bits=[]
    while p and p!=q:
        if 2*p<=q:q-=p;bits.append(0)
        else:p,q=2*p-q,p;bits.append(1)
    value=F(int(p!=0))
    for bit in bits[::-1]:value=(value+bit)/2
    return value
table=[(F(1,4),1891447,12917001,2572814263050),(F(1,2),1614661,11025596,2169849747838),(F(3,4),1614655,11025554,1797531860674),(F(1),1568319,9180239,1505850667656)]
for theta,p,q,m in table:
    u=F(p,q);v=u/(1-(1-theta)*u)
    assert 0<v<=1 and v/(1+(1-theta)*v)==u
    assert c+F(m,10**12)*image(u)<v<c+F(m+1,10**12)*image(u)
checks=0
for q in range(2,84):
    for d in range(1,q):
        theta=F(d,q)
        for k in range(1,18):
            v=1/(theta+k);u=v/(1+(1-theta)*v)
            assert 0<v<=1 and u==F(1,k+1) and image(u)==F(1,2**k)
            checks+=1
print('16 infeasible sign combinations, 4 calibrated rational probes and',checks,'exact reciprocal fan checks')
