"""Independent enumeration with the one-bit recurrence and exhaustive byte transition tests."""
from collections import Counter
from screen_continuant_phases import candidates, fails

def step(r,c,a,b):
    bit = c % 2
    return (c+bit*r)//2, a if bit else a+b, a+b if bit else b

def advance(r,c,a,b,n):
    for _ in range(n):
        c,a,b = step(r,c,a,b)
    return c,a,b

for r in range(1,256,2):
    for c in range(256):
        u = (-c * pow(r,-1,256)) % 256
        a,b = 3,5
        for j in range(8):
            if (u >> j) & 1: b += a
            else: a += b
        assert advance(r,c,3,5,8) == ((c+u*r)//256,a,b)

hist=Counter()
for m,r,e,k in candidates(10**15):
    c=(r-e)//2
    assert (c+2380225040660595744*r) % (1<<64) == 0
    h=fails(r,e,352)
    assert h is not None
    hist[h]+=1
assert sum(hist.values())==168447 and max(hist)==306
print(sum(hist.values()), 'candidate pairs, latest first rejection', max(hist),
      'and', 128*256, 'byte transitions verified')
