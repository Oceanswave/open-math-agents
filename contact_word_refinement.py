"""Refine contact words at every starting position and verify each geometric cut by exact determinants."""
from bisect import bisect_right
from functools import lru_cache
import sys
from check_contact_repetitions import best
sys.setrecursionlimit(20000)


@lru_cache(maxsize=131072)
def weights(n,j):
    if j == 1 << n:
        return 0,1
    if n == 0:
        return 1,0
    u,v=weights(n-1,j>>1)
    if not j&1:
        return u,v
    a,b=weights(n-1,(j>>1)+1)
    return u+a,v+b


def refine(depth, neighborhood=3):
    possible={0}
    hull=[(0,0,1)]
    for n in range(1,depth+1):
        size=1<<n
        mask=(size>>1)-1
        children={j for w in possible for j in (2*w,2*w+1) if (j&mask) in possible}
        if n==2:
            children.discard(0)
        if n==6:
            children.discard(63)
        vertices={2*i:(a,b) for i,a,b in hull}
        for j in children:
            for k in range(max(0,j-neighborhood),min(j+neighborhood+2,size)):
                if k not in vertices:
                    b,a=weights(n,k)
                    vertices[k]=a,b
        hull=[]
        for k,(e,f) in sorted(vertices.items()):
            while len(hull)>1:
                i,a,b=hull[-2]
                j,c,d=hull[-1]
                if (k-i)*(c*b-a*d)*f < (j-i)*(e*b-a*f)*d:
                    break
                hull.pop()
            hull.append((k,e,f))
        ids=[i for i,_,_ in hull]
        possible=set()
        for j in children:
            h=bisect_right(ids,j)-1
            if h+1<len(hull):
                l,a,b=hull[h]
                k,e,f=hull[h+1]
                d,c=weights(n,j)
                A=(j+1-l)*(b*e-a*f)
                B=(k-l)*(b*c-a*d)
                if l<j<k and b*c-a*d>0 and d*e-c*f>0 and A*d<B*f and A*c<=B*e:
                    continue
            possible.add(j)
        # Any infinite forward tail can advance forever in the overlap graph.
        while True:
            left={w>>1 for w in possible}
            valid={w for w in possible if (w&mask) in left}
            if valid==possible:
                break
            possible=valid
        yield n,possible,len(hull)


def core(words,n):
    mask=(1<<(n-1))-1
    rounds=0
    while True:
        ends={w&mask for w in words}
        valid={w for w in words if (w>>1) in ends}
        if valid==words:
            return words,rounds
        words=valid
        rounds+=1


def return_words(words,n):
    mask=(1<<(n-1))-1
    branch={j>>1 for j in words if (j^1) in words}
    if len(branch)!=1:
        return []
    start=branch.pop()
    result=[]
    for first in [0,1]:
        v=start
        word=''
        bit=first
        while True:
            word+=str(bit)
            v=(2*v+bit)&mask
            if v==start:
                break
            assert len(word)<=len(words)
            bit=int(2*v+1 in words)
        result.append(word)
    return result


if __name__=='__main__':
    end=int(sys.argv[1])
    for n,words,hull in refine(end):
        if n>=16 and (n%25==0 or n in (56,100,145,end)):
            recurrent,steps=core(words,n)
            returns=return_words(recurrent,n)
            surplus=min(best(w,n)[0] for w in recurrent) if n<=320 else None
            print(n,len(words),len(recurrent),steps,hull,surplus,[(len(w),w.count('0')) for w in returns],flush=True)

