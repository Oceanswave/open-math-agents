"""Compare rational levels by two Farey words, integer quadratics and no image expansion."""
from fractions import Fraction as Q
from math import gcd
from verify_arithmetic_split import cell,direct

def word(q):
    rem=q.numerator
    seen={}
    digits=[]
    while rem not in seen:
        seen[rem]=len(digits)
        bit,rem=divmod(2*rem,q.denominator)
        digits.append(bit)
    e=seen[rem]
    def value(bits):
        n=0
        for bit in bits:n=2*n+bit
        return n
    d=len(digits)-e;j=value(digits[:e]);i=value(digits[e:])
    assert q==(j+Q(i,(1<<d)-1))/(1<<e)
    return e,j,d,i

def compare(q,x):
    e,j,d,i=word(q)
    A,B,C,D=cell(e,j)
    p=x.numerator;k=x.denominator
    if B*p<A*k:return -1
    if D*p>C*k:return 1
    u=C*k-D*p;v=B*p-A*k
    a,b,c,h=cell(d,i)
    res=(a*u+c*v)*(u+v)-v*(b*u+h*v)
    return (res<0)-(res>0)

def main():
    levels=sorted({Q(p,q) for q in range(1,36) for p in range(q)})
    xs=sorted({Q(p,q) for q in range(1,40) for p in range(q+1)})
    images={x:direct(x) for x in xs}
    seen=0
    for target in levels:
        for x in xs:
            y=images[x]
            assert compare(target,x)==(y>target)-(y<target)
            seen+=1
    times=[]
    for n,i in [(5,13),(9,215),(10,430),(14,6887),(16,27549)]:
        a,b,c,d=cell(n,i)
        z=Q(2*i+1,2<<n)
        L=max(Q(5,12),Q(i,1<<n),Q(a,b))
        R=min(Q(3,7),Q(i+1,1<<n),Q(c,d))
        t=z
        for k in (1,2):
            if compare(L,t)<0 or compare(R,t)>0:
                times.append(k)
                break
            t=direct(t)
    assert times==[2,1,1,1,1]
    print(f'{seen:,} exact comparisons for {len(levels)} rational levels and {len(xs)} rational inputs agree with direct evaluation. All five exit times reproduced without computing the escaping image.')
if __name__=='__main__':main()
