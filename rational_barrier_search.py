"""Branch and bound for sup (v-c)/?(v) using exact fractions on the Stern-Brocot tree."""
from fractions import Fraction as F
from heapq import heappop, heappush
def barrier(c,eps):
    queue=[];best=(F(0),0,1,0,0)
    def put(p,q,r,s,n,j):
        lo,hi=F(p,q),F(r,s)
        if hi<=c:return
        upper=(hi-c)*(1<<n)/j if j else F(1<<80)
        if upper>best[0]+eps:heappush(queue,(-upper,p,q,r,s,n,j))
    put(0,1,1,1,0,0)
    count=0
    while queue:
        neg,p,q,r,s,n,j=heappop(queue)
        if -neg<=best[0]+eps:break
        P,Q,J,H=p+r,q+s,2*j+1,n+1
        x=F(P,Q); v=(x-c)*(1<<H)/J
        if v>best[0]:best=(v,P,Q,H,J)
        put(p,q,P,Q,H,J-1);put(P,Q,r,s,H,J)
        count+=1
    return best,count
if __name__=='__main__':
    for c in [F(49,400),F(242,1967),F(1,8)]:
        for k in [12,24,40]:
            b,n=barrier(c,F(1,2**k));print(c,k,*b,n,float(b[0]),flush=True)
