"""Cross-check the integer prefix test by independent rational interval arithmetic."""
from fractions import Fraction
from functools import cache
from pathlib import Path

@cache
def stern(n):
    if n < 2:
        return n
    if n % 2:
        return stern(n // 2) + stern(n // 2 + 1)
    return stern(n // 2)

def endpoint(depth, i):
    m = 1 << depth
    u, v = stern(i), stern(m-i)
    return Fraction(u, u+v)

def integer_word(n, i, a):
    v = i >> (n-3*a-4)
    u = i >> (n-a)
    scale = 1 << (2*a+4)
    return scale*u < v and v+1 < scale*(u+1)

def direct(n, i):
    m = 1 << n
    left, right = Fraction(i,m), Fraction(i+1,m)
    if right < Fraction(5,12) or left > Fraction(3,7):
        return False
    if right < endpoint(n,i) or endpoint(n,i+1) < left:
        return False
    bits = format(i,'0'+str(n)+'b') if n else ''
    return all('0' in bits[a:3*a+4] and '1' in bits[a:3*a+4] for a in range((n-4)//3+1))

live = [(0,1,1,1,0)]
cells = words = 0
limit = 4096
for n in range(limit+1):
    m = 1 << n
    if n <= 13:
        reference = {i for i in range(m) if direct(n,i)}
    survivors = []
    for a,b,c,d,i in live:
        if m*5 > 12*(i+1) or 7*i > 3*m or a*m > (i+1)*b or i*d > c*m:
            continue
        if n >= 4 and (n-4) % 3 == 0 and not integer_word(n,i,(n-4)//3):
            continue
        if n <= 13:
            assert Fraction(a,b) == endpoint(n,i) and Fraction(c,d) == endpoint(n,i+1)
        survivors.append((a,b,c,d,i))
    if n <= 13:
        assert {row[-1] for row in survivors} == reference
        cells += m
        for i in range(m):
            digits=format(i,'0'+str(n)+'b') if n else ''
            for k in range((n-4)//3+1):
                word=digits[k:3*k+4]
                assert integer_word(n,i,k) == ('0' in word and '1' in word)
                words += 1
    if n == 16:
        assert [r[-1] for r in survivors] == [27549]
    if n == limit:
        known=Path(__file__).with_name('signed-digits-5000000.txt').read_text()[:n]
        assert [r[-1] for r in survivors] == [int(known,2)]
    live = [v for a,b,c,d,i in survivors for v in
            ((a,b,a+c,b+d,2*i),(a+c,b+d,c,d,2*i+1))]
print(f'{cells} exhaustive dyadic cells, {words} projected word tests, and the sparse frontier through level {limit} agree.')

