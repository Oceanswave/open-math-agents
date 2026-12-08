from itertools import product
from fractions import Fraction


def prefix_counts(bits):
    counts = [0]
    for bit in bits:
        counts.append(counts[-1] + (bit == 0))
    return counts


def rounded_window(counts, slope):
    for start, before in enumerate(counts):
        for end in range(start+1, len(counts)):
            q = (end-start)*slope
            if not q.__floor__() <= counts[end]-before <= q.__ceil__():
                return False
    return True


def admits_intercept(counts, slope):
    errors = [count-i*slope for i,count in enumerate(counts)]
    beta = max(errors)
    return 0 <= beta < 1 and all((beta+i*slope).__floor__() == count for i,count in enumerate(counts))


def check():
    slopes = [Fraction(117,605), Fraction(43,219), Fraction(233,610), Fraction(131,211)]
    tested = 0
    for length in range(11):
        for bits in product((0,1), repeat=length):
            counts = prefix_counts(bits)
            mirror = prefix_counts(tuple(1-b for b in bits))
            assert all(a+b==i for i,(a,b) in enumerate(zip(counts,mirror)))
            for slope in slopes:
                good = rounded_window(counts, slope)
                assert good == admits_intercept(counts, slope)
                assert good == rounded_window(mirror, 1-slope)
                tested += 1
    print(f'Checked floor and ceiling tests, existence of an intercept, and reflected digit counts in {tested} cases.')


if __name__ == '__main__':
    check()

