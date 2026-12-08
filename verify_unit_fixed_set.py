"""Recompute finite rational covers and check the two occupancy certificates."""
from fractions import Fraction
from hashlib import sha256


def children(v):
    b, d, l, r = v
    t = 2*l - 2*r + d - b
    return (b, b+d, 2*l, -t), (b+d, d, t, 2*r)


def possible(v):
    b, d, l, r = v
    return l <= b and r <= d


def decide_cell(v):
    live = [v]
    depth = 0
    while live:
        live = [w for w in live if possible(w)]
        if any(w[2]*w[3] >= 0 for w in live):
            return True, depth
        if not live:
            return False, depth
        live = [u for w in live for u in children(w)]
        depth += 1


def raw_children(edge):
    a,b,c,d,i,m = edge
    return (a,b,a+c,b+d,2*i,2*m), (a+c,b+d,c,d,2*i+1,2*m)


def encode(edge):
    a,b,c,d,i,m = edge
    return b,d,m*a-i*b,(i+1)*d-m*c


def main():
    # Follow the first sixteen dyadic digits directly from the initial Farey edge.
    edge = (0,1,1,1,0,1)
    for digit in f"{27549:016b}":
        edge = raw_children(edge)[int(digit)]
    seed = encode(edge)
    assert seed == (1237,697,607,302)
    layer = [edge]
    for _ in range(11):
        next_layer = []
        for edge in layer:
            kids = raw_children(edge)
            assert tuple(map(encode,kids)) == children(encode(edge))
            a,b,c,d,i,m = edge
            assert b*c-a*d == 1
            assert possible(encode(edge)) == (m*a <= (i+1)*b and i*d <= m*c)
            assert (encode(edge)[2]*encode(edge)[3] >= 0) == ((Fraction(i,m)-Fraction(a,b))*(Fraction(i+1,m)-Fraction(c,d)) <= 0)
            next_layer.extend(kids)
        layer = next_layer
    frontier = [(27549,seed)]
    decisions, greatest_depth = 0, 0
    checkpoints = {}
    for n in range(4097):
        m = 1 << (16+n)
        lowers = [Fraction(2*i+1,2*m) for i,_ in frontier]
        samples = sorted({Fraction(0),Fraction(1,2),Fraction(1),*lowers,*(1-q for q in lowers)})
        assert samples == [1-q for q in reversed(samples)]
        for (i,_),q in zip(frontier,lowers):
            assert q-Fraction(i,m) == Fraction(i+1,m)-q == Fraction(1,2*m)
        if n in (0,8,64,512,4096):
            checkpoints[n] = (len(samples),sha256(str(samples).encode()).hexdigest())
        if n == 4096:
            break
        result = []
        for i,reg in frontier:
            for bit,child in enumerate(children(reg)):
                occupied,depth = decide_cell(child)
                decisions += 1
                greatest_depth = max(greatest_depth,depth)
                if occupied:
                    result.append((2*i+bit,child))
        assert result
        frontier = result
    print("Decision calls",decisions,"maximum lookahead",greatest_depth)
    for level,(count,digest) in checkpoints.items():
        print(level,count,digest)
    return checkpoints


if __name__ == "__main__":
    main()

