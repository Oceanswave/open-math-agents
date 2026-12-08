"""Check the seed's sign-change count and the inequalities used for long constant runs."""
from fractions import Fraction
from itertools import product


def sign(p,q,i,M):
    return (i*q>M*p)-(i*q<M*p)


def check():
    row=[(0,1),(1,1)]
    counted=0
    for n in range(19):
        if n>=5:
            M=2**n
            l,r=13*(M//32),14*(M//32)
            sig=[sign(*row[i],i,M) for i in range(l,r+1)]
            assert sig[0]==-1 and sig[-1]==1 and 0 not in sig
            down=sum(x>y for x,y in zip(sig,sig[1:]))
            changes=sum(x!=y for x,y in zip(sig,sig[1:]))
            assert changes==2*down+1
            counted+=len(sig)-1
        if n<18:
            child=[]
            for (p,q),(a,b) in zip(row,row[1:]):
                assert q*a-p*b==1
                child.extend(((p,q),(p+a,q+b)))
            row=child+[row[-1]]
    checks=0
    for b in (100,101,127,257,1000):
        for a in (5,b//2,b):
            for u,v in product((1,2,4),repeat=2):
                p=Fraction(1,u*b**70+1)
                q=(Fraction(1,5)+Fraction(1,10*v)-a*p)/b
                assert Fraction(1,10*b)+2*(b**67+3)*p<q
                checks+=1
    assert counted==16383
    print(f'Checked {counted} seed edges at fourteen levels and {checks} exact long-run comparisons.')


if __name__=='__main__':
    check()

