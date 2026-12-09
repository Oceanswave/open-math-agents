"""Check the integer continuant inequality on candidate primitive scales."""
from math import gcd
from collections import Counter
U=2147483647
V=69273665
MOD=1<<67
def candidates(limit):
    top=((41*U+400*V)*limit)//(400*MOD)
    for m in range(1,top+1):
        lo=400*m*MOD//(41*U+400*V)+1
        hi=min(limit,(400*m*MOD-1)//(39*U+400*V))
        r0=(m*MOD*pow(V,-1,U))%U
        for r in range(lo+(r0-lo)%U,hi+1,U):
            e=(m*MOD-V*r)//U
            k=(r*r).bit_length()-1;P=1<<k
            if r%2 and gcd(r,e)==1 and 121*P<100*r*r<126*P and 49*P<=400*r*e and 8*r*e<P:
                yield m,r,e,k
def fails(r,e,nmax):
    phase=(r-e)//2
    A=B=1
    for n in range(1,nmax+1):
        bit=phase&1
        phase=(phase+bit*r)//2
        if bit:B+=A
        else:A+=B
        if 49*B*B+400*A*B >= 50+(504<<(n+1)):
            return n
    return None
if __name__=='__main__':
    from sys import argv
    count=Counter();rem=[]
    for m,r,e,k in candidates(int(argv[1])):
        at=fails(r,e,int(argv[2]));count[at]+=1
        if not at:rem.append((m,r,e,k))
    print(sum(count.values()),'candidates; latest detection',max((n for n in count if n),default=0),'survivors',len(rem),'first',rem[:8],flush=True)
