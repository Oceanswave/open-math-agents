"""Compare the direct stopping test with full subdivision for small integer registers."""
from itertools import product


def children(s):
    b,d,l,h=s
    g=2*l-2*h+d-b
    return (b,b+d,2*l,-g),(b+d,d,g,2*h)


def dead(t,s):
    b,d,l,h=s
    if l>b or h>d:
        return True
    return t>0 and all(dead(t-1,child) for child in children(s))


def test(b,d,l,h):
    g=2*l-2*h+d-b
    m=min(b-2*l,d-2*h)
    if g==0 or m<0:
        return 0
    k=m//abs(g)+1
    if (m<<k)>=min(b,d):
        return 0
    left,right=children((b,d,l,h))
    assert dead(k,right if g<0 else left)
    return k


count=0
worst=0
for b,d in product(range(1,25),repeat=2):
    for l,h in product(range(b//2+1),range(d//2+1)):
        k=test(b,d,l,h)
        if k:
            count+=1
            worst=max(worst,k)
assert test(1237,697,607,302)==1 and count>10000
print(f"Verified {count} finite stopping certificates against full subdivision, maximum test depth {worst}.")

