"""Certify two-step fourth-moment growth using integer polynomial coefficients."""
from itertools import combinations_with_replacement, permutations, product
from fractions import Fraction
from math import prod

# Homogenize the full bias interval with p = (9448 X + 10500 Y)/(100000 (X+Y)).
# A head or tail has the following two numerator coefficients.
DEN = 100000
HEAD = (9448,10500)
TAIL = tuple(DEN-x for x in HEAD)
GAIN_NUM, GAIN_DEN = 10001,10000
PARENT = (24348,51304,24348)
CONTROLS = tuple(combinations_with_replacement(range(3),4))


def polynomial(order):
    # Each form is evaluated on (a,b,c). An ordered chamber fixes |a-b| and |b-c|.
    left = 1 if order.index(0) > order.index(1) else -1
    right = 1 if order.index(1) > order.index(2) else -1
    terms = []
    for h,k,t in product((False,True),repeat=3):
        A,B = (1,1) if h else (left,-left)
        C,D = (1,1) if k else (right,-right)
        sign = 1 if t else -1
        form = (A,B+sign*C,sign*D)
        # Expand the three biased weights as a homogeneous polynomial in X,Y.
        weights = [0]*4
        coins = [HEAD if e else TAIL for e in (h,k,t)]
        for choices in product(range(2),repeat=3):
            weights[sum(choices)] += sum(PARENT)*GAIN_DEN*prod(coin[i] for coin,i in zip(coins,choices))
        terms.append((form,weights))
    for i,weight in enumerate(PARENT):
        form = tuple(int(j==i) for j in range(3))
        weights = [-GAIN_NUM*weight*DEN**3*m for m in (1,3,3,1)]
        terms.append((form,weights))
    return terms


def certify(order):
    terms = polynomial(order)
    # Sorted coordinates are nonnegative linear combinations of these three rays.
    rays = tuple(tuple(int(order.index(j)>=i) for j in range(3)) for i in range(3))
    stack=[(rays,0)]
    count=depth=0
    while stack:
        rays,d = stack.pop()
        vals=[[sum(x*y for x,y in zip(ray,form)) for ray in rays] for form,_ in terms]
        ok=True
        for indices in CONTROLS:
            v=[prod(x[i] for i in indices) for x in vals]
            if any(sum(m*weights[k] for m,(_,weights) in zip(v,terms))<0 for k in range(4)):
                ok=False
                break
        if ok:
            count+=1
            depth=max(depth,d)
            continue
        if d>=40:
            raise ValueError((order,rays))
        # Bisect the longest edge of the rays normalized in the unit simplex.
        norm=[tuple(Fraction(x,sum(ray)) for x in ray) for ray in rays]
        _,i,j=max((sum((x-y)**2 for x,y in zip(norm[i],norm[j])),i,j)
                  for i,j in ((0,1),(0,2),(1,2)))
        mid=tuple(x+y for x,y in zip(rays[i],rays[j]))
        for index in (i,j):
            child=list(rays)
            child[index]=mid
            stack.append((tuple(child),d+1))
    return count,depth


if __name__=='__main__':
    for order in permutations(range(3)):
        print(order,certify(order),flush=True)
