from fractions import Fraction
from itertools import product
from verify_farey_loop_traces import word

def digits(k,L,h,q):
    return [int((h+(t+1)*k)//L>(h+t*k)//L) for t in range(q)]

def verify():
    forbids=[(3,4),(3,2),(4,6),(7,63),(9,238),(10,494),(11,1006),(6,0),(6,63)]
    words=[format(v,'012b') for v in range(4096)]
    good=[s for s in words if all(format(v,'0%db'%n) not in s for n,v in forbids)]
    assert len(good)==39
    assert all(s[6:11].count('0')<=1 and 1<=s[6:].count('0')<=2 for s in good)
    a,m,b,n=1,5,1,6
    stages=tests=0
    while m+n<=130:
        L,k=m+n,a+b
        U,D=digits(k,L,k,m),digits(k,L,k-1,n)
        M=word(k,L,0,L)
        small=(M[0]+M[3])**2<2**L
        A,Mlen,B,Nlen=(a,m,k,L) if small else (k,L,b,n)
        pred=Fraction(A+B,Mlen+Nlen)
        assert Fraction(b,n)<pred<Fraction(a,m)
        for period in range(1,6):
            for row in product((0,1),repeat=period):
                ban=0 if small else 1
                if any(row[i]==row[(i+1)%period]==ban for i in range(period)):
                    continue
                arr=sum([(D,U)[tag] for tag in row],[])
                prefix=[0]
                for x in arr*(1+(Mlen+Nlen+len(arr))//len(arr)):
                    prefix.append(prefix[-1]+x)
                for h in range(1,Mlen+Nlen):
                    lo=h*pred.numerator//pred.denominator
                    hi=-(-h*pred.numerator//pred.denominator)
                    for j in range(len(arr)):
                        assert lo<=prefix[j+h]-prefix[j]<=hi
                        tests+=1
        a,m,b,n=A,Mlen,B,Nlen
        stages+=1
    print(f'Enumerated all 4096 initial windows and checked {tests} factor counts through {stages} actual trace-selected subdivisions.')

if __name__=='__main__':
    verify()

