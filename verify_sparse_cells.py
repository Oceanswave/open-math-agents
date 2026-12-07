"""Exact arithmetic checks for the translated-diagonal cover and rational census."""
from math import gcd
import json

def cells(depth,shift):
    scale=1<<depth
    rows=[(0,1,1,1,0)]
    for n in range(1,depth+1):
        N=1<<n
        new=[]
        for a,b,c,d,j in rows:
            for t in ((a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)):
                u,v,w,z,i=t
                if N*(w*scale+shift*z)>=i*z*scale and N*(u*scale+shift*v)<=(i+1)*v*scale:
                    new.append(t)
        rows=new
    return {t[-1] for t in rows}

def question(p,q):
    if p==0:return 0,1
    x=p;y=q-p
    v=n=0
    while y:
        if x<=y:
            k=y//x;y-=k*x;v<<=k
        else:
            k=(x-1)//y;x-=k*y;v=(v<<k)+(1<<k)-1
        n+=k
    return v+1,1<<n

def check():
    runs={}; bins={}
    for n in [0,8,16,24,32,64,128,256,512,1024]:
        by_shift=[cells(n,t) for t in (-1,0,1)]
        merged=set.union(*by_shift)
        assert max(map(len,by_shift))<=64**(n//8)
        runs[n]={'translated_counts':list(map(len,by_shift)),'combined_cells':len(merged)}
        if n<=16:bins[n]=merged
    count=0;near=[]
    for q in range(1,1537):
        for p in range(q+1):
            if gcd(p,q)!=1:continue
            count+=1
            v,w=question(p,q)
            if q*abs(v*q-p*w)<=w:near.append([p,q])
            for n,B in bins.items():
                M=1<<n
                if M*abs(v*q-p*w)>q*w:continue
                i=min(M-1,M*v//w)
                assert i in B and (i-1)*q<=M*p<=(i+2)*q
    return {'depths':runs,'rationals_checked':count,'through_denominator':1536,'inverse_square_exceptions':near}

if __name__=='__main__':print(json.dumps(check(),indent=2))

