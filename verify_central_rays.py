"""Replay signed ray cutoffs against independently enumerated Stern–Brocot rows."""
from fractions import Fraction as Q
from verify_row_sweeps import row, LazyRow
from verify_arithmetic_split import cell

def stops(M, j, L, C, R):
    q=C.denominator
    D=M*C.numerator-j*q
    A=abs(D)
    if not D:
        return None
    binary=(q//A).bit_length()
    d=L.denominator if D>0 else R.denominator
    linear=0 if d>M//A else (M//A-d)//q+1
    return (linear,binary) if D>0 else (binary,linear)

def actual(V, h, j):
    M=1<<h
    return max(Q(j,M),V[j])<=min(Q(j+1,M),V[j+1])

def main():
    rows=[row(h) for h in range(17)]
    vertices=checks=zeros=0
    for m in range(1,12):
        M=1<<m
        V=rows[m]
        for j in range(1,M):
            times=stops(M,j,*V[j-1:j+2])
            if times is None:
                assert j*2==M
                zeros+=1
                continue
            vertices+=1
            for k in range(min(8,16-m)+1):
                U=rows[m+k]
                I=j<<k
                assert actual(U,m+k,I-1)==(k<times[0])
                assert actual(U,m+k,I)==(k<times[1])
                checks+=2
    cases=[]
    for n,i in [(5,13),(9,215),(10,430),(14,6887),(16,27549)]:
        M=1<<n
        a,b,c,d=cell(n,i)
        L,C,R=Q(a,b),Q(a+c,b+d),Q(c,d)
        j=2*i+1
        D=2*M*C.numerator-j*C.denominator
        s,t=stops(2*M,j,L,C,R)
        z=Q(j,2*M)
        lower=max(Q(5,12),Q(i,M),L)
        upper=min(Q(3,7),Q(i+1,M),R)
        quick=z-Q(1,(2*M)<<s)<=lower or upper<=z+Q(1,(2*M)<<t)
        for k in {0,s,t,max(s-1,0),max(t-1,0),max(s,t)+1}:
            U=LazyRow(n+1+k)
            assert actual(U,n+1+k,(j<<k)-1)==(k<s)
            assert actual(U,n+1+k,j<<k)==(k<t)
        cases.append((D,s,t,quick))
    assert cases==[(-1,5,4,False),(-40,2,1,True),(-9,5,1,True),(-151,3,1,True),(70,1,5,True)]
    print(f'{vertices} displaced vertices, {zeros} fixed midpoints, {checks} comparisons of adjacent closed cells. Five candidate results {cases}.')

if __name__=='__main__':main()

