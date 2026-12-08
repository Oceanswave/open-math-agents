"""Exact forward-orbit bounds using dyadic rounding through Stern--Brocot vertices."""
from argparse import ArgumentParser
from pathlib import Path

def path_boxes(stop):
    a,b,c,d,j,m=520,1237,293,697,27549,65536
    for t in range(stop+1):
        yield (a,b,c,d,j,m)
        if 2*m*(a+c)<=(2*j+1)*(b+d):
            c,d=a+c,b+d
            j,m=2*j,2*m
        else:
            a,b=a+c,b+d
            j,m=2*j+1,2*m

def rounded(x,P,up):
    den=1<<P
    if x in (0,den):return x
    L,R=x,den-x
    depth=j=0
    while depth<P:
        if L==R:return (2*j+1)<<(P-depth-1)
        if L<R:
            run=min((R-1)//L,P-depth)
            R-=run*L
            j<<=run
        else:
            run=min((L-1)//R,P-depth)
            L-=run*R
            j=((j+1)<<run)-1
        depth+=run
    return j+int(up)

def stern(P,j):
    if j==1<<P:return (1,1)
    a,b,c,d=0,1,1,1
    for i in range(P-1,-1,-1):
        if (j>>i)&1:a,b=a+c,b+d
        else:c,d=a+c,b+d
    return a,b

def endpoint_chain(n,j,right,margin=16):
    P=16+n+margin
    m=1<<P
    x=(j+int(right))<<margin
    chain=[x]
    while 7*x<=3*m if right else 12*x>=5*m:
        y=rounded(x,P,not right)
        if right and y<=x or not right and y>=x:raise ValueError('insufficient grid precision')
        a,b=stern(P,y)
        assert (a*m<=b*x if right else b*x<=a*m)
        chain.append(y)
        x=y
    return P,chain

def run(points):
    points=set(points)
    result=[]
    for n,(_,_,_,_,j,_) in enumerate(path_boxes(max(points))):
        if n not in points:continue
        row=[]
        for right in [False,True]:
            for extra in [8,16,32,64,128,256]:
                try:
                    p,chain=endpoint_chain(n,j,right,extra)
                    break
                except ValueError:pass
            else:raise ValueError(n)
            row.append((p,chain))
        result.append((n,*row))
    return result

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('depths',nargs='*',type=int)
    args=parser.parse_args()
    record=Path(__file__).resolve().with_name("orbit-ladders-depths.tsv")
    rows=[list(map(int,line.split())) for line in record.read_text().splitlines()]
    points=args.depths or [r[0] for r in rows]
    result=[[n,p,len(l)-1,q,len(r)-1] for n,(p,l),(q,r) in run(points)]
    if not args.depths:assert result==rows
    for row in result:print(*row)

