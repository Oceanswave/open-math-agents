"""Identify dyadic words whose upper left corner reaches an upper chord of the inverse Farey mesh."""
import argparse
from fractions import Fraction
from itertools import pairwise
def mesh(n):
    row=[(0,1),(1,1)]
    for _ in range(n):
        row=[z for ((a,b),(c,d)) in pairwise(row) for z in ((a,b),(a+c,b+d))]+[row[-1]]
    return row

def upper(n,num=0,den=1):
    pts=[(a*den,den*(b-a)+num*a) for a,b in mesh(n)]
    hull=[]
    def cross(i,j,k):
        a,b=pts[i]; c,d=pts[j]; e,f=pts[k]
        return (k-i)*(c*b-a*d)*f-(j-i)*(e*b-a*f)*d
    for i,(_,d) in enumerate(pts):
        if not d:continue
        while len(hull)>1 and cross(hull[-2],hull[-1],i)>=0:
            hull.pop()
        hull.append(i)
    words={}
    possible=set(range(2**n))
    for i,k in pairwise(hull):
        a,b=pts[i];e,f=pts[k]
        for j in range(i+1,k):
            c,d=pts[j]
            if (k-i)*(c*b-a*d)*f>(j+1-i)*(e*b-a*f)*d:
                possible.remove(j)
                words[j]=(i,k)
    return hull,possible,words
def core(possible,n):
    edges=set(possible)
    mask=(1<<(n-1))-1
    while True:
        left={k>>1 for k in edges}; right={k&mask for k in edges}
        cut={k for k in edges if k>>1 in right and k&mask in left}
        if edges==cut:return edges
        edges=cut
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);args=ap.parse_args();n=args.n
    hull,poss,wit=upper(n);edges=core(poss,n)
    print(n,'hull',len(hull),'possible',len(poss),'recurrent core',len(edges))
    words=[format(j,'0%db'%n) for j in edges]
    print('longest complete bounded runs of both symbols')
    import re
    print([max((len(a) for z in words for a in re.findall('(?='+str(1-v)+'('+str(v)+'+)'+str(1-v)+')',z)),default=0) for v in (0,1)])
    print('some recurrent words',sorted(words)[len(words)//3:len(words)//3+12])

