"""Search for simultaneous mediant and midpoint witnesses using exact arithmetic."""
from fractions import Fraction as Q
from math import gcd
def sides(x):
    """Binary Stern–Brocot path of a reduced rational, ending in the dyadic midpoint."""
    a,b=x.numerator,x.denominator-x.numerator
    path=[]
    while a!=b:
        if a<b:
            k=(b-1)//a
            path.append((0,k));b-=k*a
        else:
            k=(a-1)//b
            path.append((1,k));a-=k*b
    assert a==b==1
    return path
def image(x):
    n=i=0
    for bit,k in sides(x):
        i=(i<<k)+(((1<<k)-1) if bit else 0)
        n+=k
    return Q(2*i+1,1<<(n+1))
def allowance(q):
    D=max(12,q.bit_length())
    return D+2*(D+4).bit_length()+8
def margins(M,i,p,q):
    W=allowance(q)*q
    return W*i*q+M<=W*M*p and W*M*p+M<=W*(i+1)*q
def walk(depth):
    cells=[(0,0,1,1,1)]
    flagged=[]
    for n in range(depth+1):
        M=1<<n
        out=[]
        for i,a,b,c,d in cells:
            assert b*c-a*d==1
            p,q=a+c,b+d
            if 2*M*a<(2*i+1)*b and (2*i+1)*d<2*M*c and i*q<M*p<(i+1)*q:
                y=Q(p,q);z=Q(2*i+1,2*M)
                if Q(5,12)<min(y,z)<=max(y,z)<Q(3,7) and margins(M,i,p,q):
                    assert image(y)==z
                    w=image(z)
                    feasible=(Q(a,b)<=w<=Q(c,d) and Q(i,M)<=w<=Q(i+1,M))
                    flagged.append((n,i,feasible))
            for j,A,B,C,D in ((2*i,a,b,p,q),(2*i+1,p,q,c,d)):
                if 12*(j+1)<10*M or 7*j>6*M or A*2*M>(j+1)*B or j*D>C*2*M:continue
                out.append((j,A,B,C,D))
        cells=out
    return flagged
if __name__=='__main__':
    flag=walk(8192)
    assert flag==[(5,13,True),(9,215,False),(10,430,False),(14,6887,False),(16,27549,False)]
    assert image(Q(27,64))==Q(217,512) and image(Q(217,512))==Q(7079,16384)>Q(3,7)
    print('Split witnesses passing both center tests and the central rational margins:',flag)
    # Check the denominator minimum and uniqueness on small, independently chosen rational intervals.
    count=0
    for depth in range(8):
        row=[(0,1,1,1)]
        for _ in range(depth):
            row=[cell for a,b,c,d in row for cell in ((a,b,a+c,b+d),(a+c,b+d,c,d))]
        for a,b,c,d in row:
            q=b+d
            records=[(i,j) for j in range(1,q+1) for i in range((a*j)//b+1,(c*j-1)//d+1)]
            assert records==[(a+c,q)]
            count+=1
    print(f"{count} unique least-denominator mediants checked by integer enumeration.")

