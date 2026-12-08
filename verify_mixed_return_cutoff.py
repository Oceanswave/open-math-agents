from fractions import Fraction
from itertools import product
from math import gcd


def verify():
    schedules = 0
    comparisons = 0
    for L in range(4, 39):
        for k in range(1, L):
            if gcd(k, L) != 1:
                continue
            m = -pow(k, -1, L) % L
            n = L - m
            gains = Fraction(1) + Fraction(1, 4 ** (L + 2))
            assert 2**L * gains**2 < 2**L + 1
            for labels in product((0, 1), repeat=7):
                states = []
                starts = []
                for label in labels * 2:
                    starts.append(len(states))
                    h = k if label == 0 else k - 1
                    period = m if label == 0 else n
                    arc = [(h + t*k) % L for t in range(period)]
                    assert all(v not in (k-1, k) for v in arc[1:])
                    states.extend(arc)
                digits = [int((h+k)//L == 0) for h in states]
                for i in range(5):
                    u, v = starts[i], starts[i+2]
                    if v + L - 1 > len(states):
                        continue
                    a = digits[u:u+L-1]
                    b = digits[v:v+L-1]
                    assert len(a) == len(b) == L-1
                    if labels[i] != labels[i+2]:
                        assert a[:-1] == b[:-1]
                        assert (a < b) == (labels[i] < labels[i+2])
                        comparisons += 1
                schedules += 1
    tails = 0
    for labels in product((0, 1), repeat=13):
        for u in (0, 1):
            if any(labels[i:i+3] == (1-u,u,u) for i in range(11)):
                continue
            if 1-u not in labels:
                continue
            first = labels.index(1-u)
            assert all(labels[i:i+2] != (u,u) for i in range(first, 12))
            for q in (1, 6, 43):
                start, T, C = 8, 11, 4
                if first*q < T+start+2*q+C:
                    assert T+start+first*q < 2*(T+start)+2*q+C
            tails += 1
    print(f'Checked {schedules} return schedules, {comparisons} strict suffix orders and {tails} finite cutoff cases.')


if __name__ == '__main__':
    verify()

