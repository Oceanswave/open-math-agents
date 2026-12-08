"""Independently check the width estimates and the finite suffix-tree certificate."""
from fractions import Fraction as F
from itertools import groupby
from pathlib import Path


def polynomials(word,n):
    a,b,c,d=1,0,0,1
    values=[(0,1,0)]
    for bit in reversed(range(n)):
        if word >> bit & 1:
            a,b = a+c,b+d
        else:
            c,d = a+c,b+d
        values.append((a*c,a*d+b*c,b*d))
    return values


def can_set_record(word,n):
    rows=polynomials(word,n)
    return all(any(y < x*(1<<(n-k)) for x,y in zip(src,rows[-1]))
               for k,src in enumerate(rows[:-1]))


def run():
    pairs=0
    for b in range(1,21):
        for d in range(1,21):
            w=b+d
            for t in range(1,21):
                B,D=b+t*w,d+t*w
                l,r=F(1,B*w),F(1,D*w)
                inner=F(1,(B+w)*w)+F(1,w*(D+w))
                assert r<=2*l and l<=2*r and inner<=2*min(l,r)
                pairs+=1
    words=[0]
    sizes=[]
    for n in range(1,18):
        words=[v for w in words for v in (w,w+(1<<(n-1)))
               if (n!=5 or v not in (0,31)) and can_set_record(v,n)]
        sizes.append(len(words))
        if n==16:
            assert sorted(f'{i:016b}' for i in words)==['0110111000010000','1001000111101111']
    assert sizes==[2,2,4,4,6,6,8,14,16,10,8,6,6,6,6,2,0],sizes
    bits=(Path(__file__).resolve().parent/'signed-digits-5000000.txt').read_text().strip()
    groups=[sum(1 for _ in g) for _,g in groupby(bits)]
    pos=0
    ends=[]
    for length in groups:
        pos+=length
        if pos<len(bits) and pos>=16 and length>=5:
            ends.append(pos)
    assert all(bits[n-5:n] in ('00000','11111') and bits[n]!=bits[n-1] for n in ends)
    assert len(ends)==sum(first!=second and bits[n-5:n] in ('00000','11111')
        for n,(first,second) in enumerate(zip(bits[15:-1],bits[16:]),16))
    print(f'{pairs} adjacent-width checks; exact suffix counts {sizes}; '
          f'{len(ends):,} completed runs of length at least five at depths 16 through {len(bits)-1:,}.')
if __name__=='__main__':run()

