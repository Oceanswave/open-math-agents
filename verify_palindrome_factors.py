"""Compare the palindrome criterion with intercepts, using exact quadratic slopes."""
from functools import lru_cache
from math import isqrt


def audit(d, k, depth=16, bracket_limit=41):
    @lru_cache(None)
    def floor(h):
        if h < 0:
            return -floor(-h) - 1
        return isqrt(h*h*d) // k

    def ceiling(h):
        return -floor(-h)

    @lru_cache(None)
    def words(h):
        # All discontinuities of the right-continuous intercept coding.
        return {
            tuple(floor(i + 1 - cut) - floor(i - cut) for i in range(h))
            for cut in range(h + 1)
        }

    def frac_lt(i, j):
        assert i != j
        return floor(j-i) == floor(j)-floor(i)

    def record(h):
        return (all(frac_lt(i,h) for i in range(1,h)) or
                all(frac_lt(h,i) for i in range(1,h)))

    accepted = {0}
    count = 0
    for h in range(1, depth+1):
        mask = (1 << (h-1)) - 1
        certified = set()
        for word in range(1 << h):
            if word >> 1 in accepted and word & mask in accepted:
                bits = format(word, '0'+str(h)+'b')
                if (bits != bits[::-1] or not record(h) or
                        floor(h) <= word.bit_count() <= ceiling(h)):
                    certified.add(word)
        raw = {sum(b << j for j,b in enumerate(reversed(w))) for w in words(h)}
        assert certified == raw and len(raw) == h+1
        accepted = certified
        count += 1 << h

    a,m,b,n = 1,1,0,1
    brackets = contexts = 0
    while m+n <= bracket_limit:
        h = m+n
        high = a+b > floor(h)
        for q in range(max(m,n)+1,h):
            assert not record(q)
        assert record(h)
        previous = words(h-1)
        shortest = {w+(digit,) for w in previous for digit in (0,1)
                    if w[1:]+(digit,) in previous and w+(digit,) not in words(h)}
        profile = (0,)+tuple((ceiling if high else floor)(i) for i in range(1,h))+(
            (ceiling(h)+1 if high else floor(h)-1),)
        expected = tuple(v-u for u,v in zip(profile,profile[1:]))
        # At small early mediants the unique forbidden integer profile can have
        # a nonbinary increment, in which case no binary candidate exists.
        binary = all(digit in (0,1) for digit in expected)
        assert shortest == ({expected} if binary else set())
        if binary:
            assert expected == expected[::-1]
            paths = {expected}
            for r in range(1,m if high else n):
                paths = {w+(digit,) for w in paths for digit in (0,1)
                         if (w+(digit,))[-(h-1):] in previous}
                assert paths
                for w in paths:
                    assert sum(w[-r:]) == (floor if high else ceiling)(r)
                    contexts += 1
        if high:
            a,m=a+b,h
        else:
            b,n=a+b,h
        brackets += 1
    return count, brackets, contexts


if __name__ == '__main__':
    rows=[audit(d,k) for d,k in [(2,8),(3,9),(5,11),(2,4),(3,4),(2,2),(7,3)]]
    print('binary words, Farey brackets, forced exterior counts:',
          *(sum(row[i] for row in rows) for i in range(3)))

