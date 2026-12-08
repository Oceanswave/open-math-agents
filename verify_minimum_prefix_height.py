"""Check the minimum denominator of closed dyadic cells in two independent ways."""
def minimum(M,i):
    if i==0 or i+1==M:
        return (0 if i==0 else 1),1
    a,b,c,d=0,1,1,1
    while True:
        p,q=a+c,b+d
        if M*p<i*q:
            k=(i*b-M*a-1)//(M*c-i*d)
            assert k>=1
            a,b=a+k*c,b+k*d
        elif (i+1)*q<M*p:
            k=(M*c-(i+1)*d-1)//((i+1)*b-M*a)
            assert k>=1
            c,d=c+k*a,d+k*b
        else:
            assert b*c-a*d==1 and M*a<i*b and (i+1)*d<M*c
            return p,q

def naive(M,i):
    for q in range(1,M+1):
        p=(i*q+M-1)//M
        if M*p<=(i+1)*q:return q
    raise AssertionError

small=0
for n in range(1,13):
    M=1<<n
    for i in range(M):
        assert minimum(M,i)[1]==naive(M,i)
        small+=1

def allowance(q):
    D=max(12,q.bit_length())
    return D+2*(D+4).bit_length()+8

cells=[(0,0,1,1,1)]
tested=total=0
def visits(n):
    global cells
    M=1<<n
    out=[]
    for i,a,b,c,d in cells:
        for j,A,B,C,D in ((2*i,a,b,a+c,b+d),(2*i+1,a+c,b+d,c,d)):
            if 12*(j+1)<5*M or 7*j>3*M or A*M>(j+1)*B or j*D>C*M:continue
            out.append((j,A,B,C,D))
    cells=out
    return M

seed=None
for n in range(1,2049):
    M=visits(n)
    assert cells
    if n==33:
        assert len(cells)==1
        seed=cells[0][0]
    if n>=16:
        for i,*_ in cells:
            p,q=minimum(M,i)
            total+=1
            tested+=M<=allowance(q)*q*q
assert tested==total
for h in range(1,12):
    w=1<<h
    v=seed>>(33-3*h)
    assert v%(w*w+w+1)!=0
print(f"All {small:,} dyadic cells through depth 12 agree with denominator enumeration. All {total:,} intersecting seed cells at depths 16–2048 pass the height test. Initial periods 1–11 checked directly.")

