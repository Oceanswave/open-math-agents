"""Exact upper chords on the limiting projective Farey mesh, with adaptive dyadic refinement."""
from bisect import bisect_right
from itertools import pairwise
import argparse

def rows(depth):
    cells={0:((0,1),(1,0))}
    hull=[(0,(0,1))]
    for n in range(1,depth+1):
        children={}
        pts={2*j:p for j,p in hull}
        for j,((a,b),(c,d)) in cells.items():
            l=(a,b);r=(c,d);v=(a+c,b+d)
            children[2*j]=(l,v);children[2*j+1]=(v,r)
            pts[2*j]=l;pts[2*j+1]=v
            if d:pts[2*j+2]=r
        hull=[]
        for k,(e,f) in sorted(pts.items()):
            while len(hull)>1:
                i,(a,b)=hull[-2];j,(c,d)=hull[-1]
                if (k-i)*(c*b-a*d)*f < (j-i)*(e*b-a*f)*d:break
                hull.pop()
            hull.append((k,(e,f)))
        keys=[j for j,p in hull]
        cells={}
        for j,(l,r) in children.items():
            h=bisect_right(keys,j)-1
            if h+1<len(hull):
                i,(a,b)=hull[h];k,(e,f)=hull[h+1];c,d=l
                if (k-i)*(c*b-a*d)*f > (j+1-i)*(e*b-a*f)*d:
                    continue
            cells[j]=(l,r)
        yield n,hull,cells

def admissible_prefix(cells,n,w):
    if len(w)>n:return True
    x=int(w,2)
    s=n-len(w)
    return any(j>>s==x for j in cells)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('depth',type=int)
    args=ap.parse_args()
    import re
    for n,h,c in rows(args.depth):
        if n>15 and (n<22 or n%10==0):
            # All runs in a sufficiently late suffix come between two successive zeros.
            # Query full patterns 5, then k runs of four, then 5.
            gaps=[k for k in range(0,min(30,(n-13)//5+1)) if admissible_prefix(c,n,'0'+'111110'+'11110'*k+'111110')]
            print(n,'hull',len(h),'cells',len(c),'possible numbers of fours between fives',gaps,flush=True)

