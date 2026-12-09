"""Exact branch and bound for the signed, projectively corrected barriers."""
from fractions import Fraction as Q
from heapq import heappush, heappop
def search(c,h,eps):
    cap=1/(2-h)
    def g(x):
        return x/(1-(1-h)*x)
    best=(Q(0),0,1,0,0)
    queue=[]
    def put(a,b,d,e,n,j):
        lo=Q(a,b)
        hi=min(cap,Q(d,e))
        if lo>cap or g(hi)<=c:return
        up=(g(hi)-c)*(1<<n)/j if j else Q(1<<80)
        if up>best[0]+eps:heappush(queue,(-up,a,b,d,e,n,j))
    put(0,1,1,1,0,0)
    count=0
    while queue:
        neg,a,b,d,e,n,j=heappop(queue)
        if -neg<=best[0]+eps:break
        p,q=a+d,b+e
        k=2*j+1
        s=n+1
        x=Q(p,q)
        if x<=cap:
            score=(g(x)-c)*(1<<s)/k
            if score>best[0]:best=(score,p,q,s,k)
        put(a,b,p,q,s,k-1)
        put(p,q,d,e,s,k)
        count+=1
    return best,count
if __name__=='__main__':
    for c in [Q(242,1967),Q(49,400)]:
        for h in [Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)]:
            best,k=search(c,h,Q(1,10**12))
            print(c,h,float(best[0]),best[1:],k)
