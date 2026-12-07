"""Compare rational Farey grids, recursive bounds, and the signed sibling tree."""
from fractions import Fraction as F
from functools import cache
from verify_fan_decisions import children, alive


@cache
def vertices(depth):
    if depth == 0:
        return ((0, 1), (1, 1))
    old = vertices(depth-1)
    row = [old[0]]
    for (a,b),(c,d) in zip(old, old[1:]):
        row.extend(((a+c,b+d),(c,d)))
    return tuple(row)


def samples(q,e,M,h):
    scale = 1 << h
    values = []
    for i,(a,b) in enumerate(vertices(h)):
        H = (b-a)*q+a*e
        values.append(F(a,q*H)-F(i,scale*M))
    return values


def bracket(q,e,M,h):
    v = samples(q,e,M,h)
    return max(v),max(v[1:])+F(1,(1<<h)*M)


def recursive(q,e,M,h):
    if h == 0:
        return max(0,F(1,q*e)-F(1,M)),F(1,q*e)
    a,b = recursive(q,q+e,2*M,h-1)
    x,y = recursive(q+e,e,2*M,h-1)
    t = F(1,q*(q+e))-F(1,2*M)
    return max(a,t+x),max(b,t+y)


def compare(s,M,h):
    b,d,l,r = s
    G = 2*l-2*r+d-b
    if not G:
        return None
    q,e,delta = b+d,b if G>0 else d,abs(G)
    E = F(delta,M*q)
    sib = children(s)[0 if G>0 else 1]
    T = 1<<h
    vals = samples(q,e,M,h)
    low,upper = max(vals),max(vals[1:])+F(1,T*M)
    passed = all(T*M*a < ((b0-a)*q+a*e)*(T*delta+(i-1)*q)
                 for i,(a,b0) in enumerate(vertices(h)) if i)
    assert passed == (upper<E)
    if passed:
        assert not alive(sib,h)
    red = any(T*M*a > ((b0-a)*q+a*e)*(T*delta+i*q)
              for i,(a,b0) in enumerate(vertices(h)))
    assert red == (E<low)
    if red:
        assert alive(sib,h+4)
    return 'upper' if passed else ('lower' if red else 'undecided')


def main():
    boxes = 0
    for q in (1,2,5,13,55):
        for e in (1,3,17,41):
            for M in (1,4,19,128):
                lo,hi = bracket(q,e,M,0)
                for h in range(1,8):
                    low,upper = bracket(q,e,M,h)
                    assert recursive(q,e,M,h)==(low,upper)
                    assert lo<=low<=upper<=hi and upper-low<=F(1,(1<<h)*M)
                    lo,hi=low,upper
                    boxes+=1
    evidence = {s:0 for s in ('upper','lower','undecided')}
    for b in range(4,18):
        for d in range(4,18):
            for l in range(1,b//2+1):
                for r in range(1,d//2+1):
                    M=2*(b*d-b*r-d*l)
                    if M:
                        result=compare((b,d,l,r),M,4)
                        if result:
                            evidence[result]+=1
    assert min(evidence.values())>0
    s=(1237,697,607,302)
    for N in range(16,528):
        M=1<<(N+1)
        b,d,l,r=s
        assert M==2*(b*d-b*r-d*l)
        assert compare(s,M,3)=='upper'
        s=children(s)[int(2*l-2*r+d-b>0)]
    print(f'{boxes} recursive maximum bounds, signed-grid comparisons {evidence}, 512 canonical splits.')


if __name__=='__main__':
    main()
