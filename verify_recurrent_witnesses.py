"""Exact checks for repeated Farey subdivisions and the reversal witness inequality."""
from fractions import Fraction
from math import gcd


def refine(row):
    vertices = [row[0]]
    for (a, b), (c, d) in zip(row, row[1:]):
        vertices.extend([(a + c, b + d), (c, d)])
    return vertices


def scores(a, b, c, d, j, scale):
    left = j*b-scale*a
    right = scale*c-(j+1)*d
    assert d*left+b*right+b*d == scale
    if min(left, right) <= 0:
        return None
    return b*left, d*right


def main():
    row = [(0, 1), (1, 1)]
    rows = vertices = synthetic = certified = start_only = end_only = 0
    best = Fraction(0)
    for h in range(16):
        for i, (p, q) in enumerate(row):
            scale = 1 << h
            birth_scale = scale//gcd(i, scale)
            assert birth_scale <= 1 << q
            e = abs(i*q-scale*p)
            assert e == 0 or scale <= birth_scale*e
            vertices += 1
        for i, ((a,b),(c,d)) in enumerate(zip(row,row[1:])):
            assert b*c-a*d == 1
            scores(a,b,c,d,i,1 << h)
            rows += 1
            if h > 9:
                continue
            for run in range(1,9):
                for direction in (0,1):
                    t = (1 << run) - 1 if direction else 0
                    A,B,C,D = (a+run*c,b+run*d,c,d) if direction else (a,b,c+run*a,d+run*b)
                    # Place an independent dyadic interval strictly inside both selected cells.
                    scale = 1 << (18+h)
                    childscale = scale << run
                    lo = max(scale*a//b+1, (childscale*A-B*t)//(B*(1<<run))+1)
                    hi = min((scale*c-1)//d-1, (childscale*C-D*(t+1)-1)//(D*(1<<run)))
                    balance = Fraction(A*B+C*D,B*B+D*D)*scale
                    central = balance.numerator//balance.denominator
                    if lo > hi:
                        continue
                    placements = {lo, (lo+hi)//2, hi, max(lo,min(central,hi)), max(lo,min(central+1,hi))}
                    for j in sorted(placements):
                        parent = scores(a,b,c,d,j,scale)
                        child = scores(A,B,C,D,(j<<run)+t,childscale)
                        assert parent and child
                        first = (run**2+4)*min(parent)**2 < scale**2
                        second = (run**2+4)*min(child)**2 < childscale**2
                        assert first or second
                        synthetic += 1
                        certified += run == 5
                        start_only += first and not second
                        end_only += second and not first
                        if run == 5:
                            best = max(best, min(Fraction(min(parent),scale),Fraction(min(child),childscale)))
        row = refine(row)
    assert certified and start_only and end_only
    print('Actual row edges',rows,'vertices',vertices,'shifted dyadic placements',synthetic,
          'five-step placements',certified,'start only',start_only,'end only',end_only,
          'largest observed five-step minimum',best)


if __name__ == '__main__':
    main()

