"""Produce and independently verify strict k-step certificates without constructing intermediate iterates."""
from fractions import Fraction as F
from functools import lru_cache
from verify_arithmetic_split import cell,direct
def cmp(x,y):return (x>y)-(x<y)

def vertices():
    # The caller chooses the next half by sending a positive or negative sign.
    a,b,c,d,i,M=0,1,1,1,0,1
    while True:
        v=F(a+c,b+d);u=F(2*i+1,2*M)
        side=yield v,u,M.bit_length(),2*i+1
        M*=2
        if side>0:a,b,i=a+c,b+d,2*i+1
        else:c,d,i=a+c,b+d,2*i

@lru_cache(None)
def sign(k,x,y):
    if k==0 or x in (0,1):return cmp(x,y)
    if y in (0,1):return cmp(x,y)
    g=vertices();row=next(g)
    while True:
        v,u,_,_=row
        a=sign(k-1,x,v)
        b=cmp(u,y)
        if a==0:return b
        if b==0 or a==b:return a
        row=g.send(a)

def chain(k,x,y):
    s=sign(k,x,y)
    if s==0:return s,None
    if k==0:return s,[]
    g=vertices();row=next(g)
    while True:
        v,u,n,j=row
        a=sign(k-1,x,v)
        if a==s and cmp(u,y)==s:
            ss,prior=chain(k-1,x,v)
            assert ss==s
            return s,prior+[(n,j)]
        # If the middle ordinate lies on or beyond the target, move toward the actual value.
        # Otherwise move toward the target. Strictness on both sides yields a replayable chain.
        row=g.send(s if cmp(u,y)!=s else -s)

def replay(s,x,y,items):
    cur=x
    for n,j in items:
        a,b,c,d=cell(n-1,j//2)
        assert j%2==1 and 0<j<1<<n
        assert cmp(cur,F(a+c,b+d))==s
        cur=F(j,1<<n)
    assert cmp(cur,y)==s

def main():
    tests=equal=0;maxdepth=0
    for den in range(2,15):
        for a in range(1,den):
            x=F(a,den)
            direct_row=[x,direct(x)]
            direct_row.append(direct(direct_row[-1]))
            for k,actual in enumerate(direct_row):
                for q in [F(j,17) for j in range(18)]+[actual]:
                    # The exact equality targets can be extremely long dyadic words.
                    if q.denominator.bit_length()>48:continue
                    s,items=chain(k,x,q)
                    assert s==cmp(actual,q)
                    if s:replay(s,x,q,items);maxdepth=max(maxdepth,max([h for h,j in items]+[0]))
                    else:equal+=1
                    tests+=1
    x=F(27,64);q=F(3,7)
    cases=[]
    for k in (2,4,8,16,32):
        s,items=chain(k,x,q)
        assert s==1 and len(items)==k
        replay(s,x,q,items)
        cases.append((k,max(n for n,j in items)))
    print(f'{tests:,} exact comparisons, {equal} equalities and {tests-equal:,} independently replayed strict certificates. Long comparisons of the orbit of 27/64 against 3/7 (iterations, maximum Farey row): {cases}.')
if __name__=='__main__':main()
