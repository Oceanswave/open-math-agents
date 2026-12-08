"""Construct rational interval covers and verify their strict overlaps with exact arithmetic."""
from fractions import Fraction as F
from hashlib import sha256
import argparse

def farey_image(p,q):
    left,right = p,q-p
    runs = []
    while left != right:
        if left < right:
            length = (right-1)//left
            right -= length*left
            runs.append((False,length))
        else:
            length = (left-1)//right
            left -= length*right
            runs.append((True,length))
    value,scale = 1,2
    for ones,length in reversed(runs):
        next_scale = scale << length
        if ones:
            value += next_scale-scale
        scale = next_scale
    return value,scale

LEFT, RIGHT = F(5, 12), F(3, 7)

def forbidden(r, q, image):
    width = F(1, q*q)
    return (max(r-width, image) if image < r else r-width,
            min(r+width, image) if image > r else r+width)

def build(cutoff):
    data = {}
    def add(r, image):
        q = r.denominator * (cutoff // r.denominator + 1)
        assert cutoff < q <= 8*(cutoff+1)**2+cutoff+12
        bounds = forbidden(r, q, image)
        data[r] = q, bounds
        return bounds
    fl, fr = (F(*farey_image(r.numerator, r.denominator)) for r in (LEFT, RIGHT))
    add(LEFT,fl)
    add(RIGHT,fr)
    pending = [(LEFT,RIGHT,fl,fr)]
    while pending:
        a,b,fa,fb = pending.pop()
        if data[a][1][1] > data[b][1][0]:
            continue
        m = F(a.numerator+b.numerator, a.denominator+b.denominator)
        fm = (fa+fb)/2
        add(m,fm)
        pending.extend(((a,m,fa,fm),(m,b,fm,fb)))
    rows = sorted((bounds[0],bounds[1],r,q) for r,(q,bounds) in data.items())
    chain, pos, end = [], 0, LEFT
    while end <= RIGHT:
        reach = end
        while pos < len(rows) and rows[pos][0] < end:
            _, upper, r, q = rows[pos]
            if reach < upper:
                reach, choice = upper, (r.numerator*(q//r.denominator), q)
            pos += 1
        assert end < reach
        end = reach
        chain.append(choice)
    return chain

def check(cutoff, chain):
    end = LEFT
    for p,q in chain:
        assert 0 < p <= q and cutoff < q
        r = F(p,q)
        lo,hi = forbidden(r,q,F(*farey_image(r.numerator,r.denominator)))
        assert lo < end < hi
        end = hi
    assert RIGHT < end
    return len(chain), max(q for p,q in chain), sha256(''.join(f'{p}/{q}\n' for p,q in chain).encode()).hexdigest()

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended',action='store_true')
    args=parser.parse_args()
    for Q in ((0,8,32,128,256,512,1024) if args.extended else (0,8,32,128,256)):
        print(Q,*check(Q,build(Q)),flush=True)

