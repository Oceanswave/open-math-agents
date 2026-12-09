from math import ceil
from itertools import product
import argparse


def clip(poly,a,b,c):
    result=[]
    pre=poly[-1]
    wpre=a*pre[0]+b*pre[1]-c
    for cur in poly:
        w=a*cur[0]+b*cur[1]-c
        if (wpre>=0)!=(w>=0):
            t=wpre/(wpre-w)
            result.append((pre[0]+t*(cur[0]-pre[0]),pre[1]+t*(cur[1]-pre[1])))
        if w>=0:
            result.append(cur)
        pre,wpre=cur,w
    return result


def cuts(left,right,c,h=1):
    high=h/right+c/right**2
    if left<=2*c/h<=right:
        low=h*h/(4*c)
    else:
        low=max(h/right-c/right**2,h/left-c/left**2 if left>0 else -1e30)
    return high,low


def nodes(depth):
    rows=[(1,0),(0,1)]
    out=[(0,1,1,1)]
    for k in range(1,depth+1):
        new=[]
        for i,((a,b),(d,e)) in enumerate(zip(rows,rows[1:])):
            new.extend([(a,b),(a+d,b+e)])
            out.append((a+d,b+e,2*i+1,2**k))
        rows=new+[rows[-1]]
    return out


def ancestors(lo,hi,steps,depth):
    left=(1,-1,-1)
    right=(0,1,1)
    for _ in range(steps):
        a,h,j=left
        b,k,l=right
        compare=lambda v:(a-b)+(h-k)*v
        if compare(lo)>=0 and compare(hi)>=0:
            left=(a-b,h-k,2*j-l)
            outside,shared=left,(a,h,j)
        elif compare(lo)<=0 and compare(hi)<=0:
            right=(b-a,k-h,2*l-j)
            outside,shared=right,(b,k,l)
        else:
            break
        yield (*outside,-2-_)
        if depth:
            vals=[outside,shared]
            for k0 in range(depth):
                line=[]
                for v,w in zip(vals,vals[1:]):
                    u=(v[0]+w[0],v[1]+w[1],(v[2]+w[2])/2)
                    yield (*u,k0-1-_)
                    line.extend((v,u))
                vals=line+[vals[-1]]


def parts(t,lo,hi,c,depth,fan,steps=0,outer=0):
    poly=[(c,0),(1/t,0),(1/t,2**t/t),(c,2**t/t)]
    for l in range(t+1):
        lower,upper=cuts(lo+l,hi+l,c)
        poly=clip(poly,1,2.**-l,lower) if l<t else clip(poly,-1,-2.**-l,-upper)
        if not poly:
            return []
    polys=[poly]
    probes=[(s,l,1,1,2**l,l) for l in range(fan+1) for s in (1,-1) if s==-1 or l>t]
    probes += [(s,a,b,j,d,d.bit_length()-1) for a,b,j,d in nodes(depth) if b>1 for s in (1,-1)]
    for s,a,b,j,d,lev in probes:
        ymin,ymax=(lo,hi) if s==1 else (1-hi,1-lo)
        lower,upper=cuts(a+b*ymin,a+b*ymax,c,b)
        if s==1 and lev<t:
            polys=[res for P in polys if (res:=clip(P,s,j/d,lower))]
        else:
            polys=[res for P in polys for res in (clip(P,s,j/d,lower),clip(P,-s,-j/d,-upper)) if res]
        if not polys:
            break
    if polys:
        for a,h,j,lev in ancestors(lo,hi,steps,outer):
            s=1 if h>0 else -1
            u,v=sorted((a+h*lo,a+h*hi))
            lower,upper=cuts(u,v,c,abs(h))
            if s==1 and lev<t:
                polys=[res for P in polys if (res:=clip(P,s,s*j,lower))]
            else:
                polys=[res for P in polys for res in (clip(P,s,s*j,lower),clip(P,-s,-s*j,-upper)) if res]
            if not polys:break
    return polys


def scan(c,B,depth,fan,steps,outer):
    survivors={}
    for t in range(1,ceil(1/c)):
        rows=[]
        for i in range(B):
            polys=parts(t,i/B,(i+1)/B,c,depth,fan,steps,outer)
            if polys:
                rows.append((i,len(polys),polys[0][0]))
        if rows:
            survivors[t]=rows
    return survivors


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('den',type=float,nargs='+')
    parser.add_argument('--bins',type=int,default=2048)
    parser.add_argument('--depth',type=int,default=0)
    parser.add_argument('--fan',type=int,default=15)
    parser.add_argument('--steps',type=int,default=0)
    parser.add_argument('--outer',type=int,default=0)
    args=parser.parse_args()
    for den in args.den:
        surv=scan(1/den,args.bins,args.depth,args.fan,args.steps,args.outer)
        print(den,{t:(len(rows),rows[0],rows[-1]) for t,rows in surv.items()},flush=True)

