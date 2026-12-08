"""Carry the exact Farey neighbors of each surviving prefix through the next binary subdivision."""
from bisect import bisect_right
from itertools import islice
from contact_word_refinement import core
import sys

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


def language(horizon, neighborhood=3, observer=None):
    words = {0}
    hull = [(0, mpz(0), mpz(1))]
    near = {0: (mpz(0), mpz(1)), 1: (mpz(1), mpz(0))}
    for n in range(1, horizon+1):
        size = 1 << n
        mask = size//2-1
        candidates = {w*2+bit for w in words for bit in (0,1) if ((w*2+bit)&mask) in words}
        if n == 2:
            candidates.discard(0)
        if n == 6:
            candidates.discard(63)
        vertices = {2*j:(a,b) for j,a,b in hull}
        new_near = {size:(mpz(1),mpz(0))}
        for j in candidates:
            for k in range(max(0,j-neighborhood),min(size,j+neighborhood+2)):
                if k in new_near:
                    continue
                a,b = near[k//2]
                if k%2:
                    c,d = near[k//2+1]
                    a,b = a+c,b+d
                new_near[k] = a,b
        vertices.update((k,v) for k,v in new_near.items() if k<size)
        near = new_near
        hull = []
        for k,(e,f) in sorted(vertices.items()):
            while len(hull)>1:
                i,a,b = hull[-2]
                j,c,d = hull[-1]
                if (k-i)*(c*b-a*d)*f < (j-i)*(e*b-a*f)*d:
                    break
                hull.pop()
            hull.append((k,e,f))
        indices = [v[0] for v in hull]
        if observer is not None:
            observer(n, candidates, hull, near)
        words = set()
        for j in candidates:
            h = bisect_right(indices,j)-1
            if h+1 < len(hull):
                l,a,b = hull[h]
                k,e,f = hull[h+1]
                c,d = near[j]
                A = (j+1-l)*(b*e-a*f)
                B = (k-l)*(b*c-a*d)
                if l<j<k and b*c>a*d and d*e>c*f and A*d<B*f and A*c<=B*e:
                    continue
            words.add(j)
        while True:
            starts={w>>1 for w in words}
            live={w for w in words if w&mask in starts}
            if words==live:
                break
            words=live
        yield n,words,len(hull)


if __name__ == '__main__':
    horizon = int(sys.argv[1]) if len(sys.argv)>1 else 1000
    for n,words,_ in language(horizon):
        if n%100==0 or n==horizon:
            common,h=core(words,n)
            print(n,len(words),len(common),h,len(common)+h,flush=True)

