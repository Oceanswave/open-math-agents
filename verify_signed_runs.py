"""Check run acceleration, both orientations, and rational endpoint obstructions."""
from itertools import product

def turn(s):
    b,d,l,h=s
    return 2*l-2*h+d-b
def step(s):
    b,d,l,h=s
    g=turn(s)
    return (b,b+d,2*l,-g) if g<=0 else (b+d,d,g,2*h)
def orient(s,left):
    b,d,l,h=s
    return s if left else (d,b,h,l)
def run(s,t):
    b,d,l,h=s
    return b,d+t*b,(1<<t)*l,d+t*b-(1<<t)*(d-h+t*l)
s=(1237,697,607,302)
total=0
while total<12000:
    left=turn(s)<0
    o=orient(s,left)
    cur=s
    t=0
    while (turn(cur)<=0)==left:
        assert run(o,t)==orient(cur,left)
        assert run(o,t+1)[3]>0
        cur=step(cur)
        t+=1
    assert run(o,t)==orient(cur,left) and run(o,t+1)[3]<=0
    assert t<o[0].bit_length()
    total+=t
    s=cur
checks=0
for b in range(2,32):
    for d in range(5*b+1,10*b+1):
        for l,h in product(range(1,b),range(1,d)):
            M=b*d-b*h-d*l
            if M<=0 or b*d>4*M:continue
            assert 5*b*l<3*M and min(26*b*l,26*d*h)<15*M
            assert d<6*b or 2*b*l<M
            checks+=1
print(f'Run formula replayed through {total:,} signed steps; {checks:,} exact endpoint comparisons.')

