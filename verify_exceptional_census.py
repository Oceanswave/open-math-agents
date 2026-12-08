"""Cross-check the rational image and the switch bound against Stern–Brocot subdivision."""
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def question(p, q):
    if not p:
        return Fraction(0)
    if p >= q:
        return Fraction(1)
    if 2*p <= q:
        return question(p, q-p)/2
    return (1+question(2*p-q, p))/2

def check(n, i, a, b, c, d, word):
    assert b*c-a*d == 1
    assert question(a,b) == Fraction(i,1<<n)
    assert question(c,d) == Fraction(i+1,1<<n)
    changes = sum(x!=y for x,y in zip(word,word[1:]))
    assert b*d >= max(n+1,1<<changes)
    if n < 15:
        check(n+1, 2*i, a,b,a+c,b+d,word+'0')
        check(n+1, 2*i+1, a+c,b+d,c,d,word+'1')

check(0,0,0,1,1,1,'')
print('Checked both rational images and the area bound in 65,535 cells.')

