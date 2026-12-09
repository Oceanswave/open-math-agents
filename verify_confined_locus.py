"""Replay the rational angle bounds and the short-vector arithmetic independently of Lean."""
from fractions import Fraction as F
from math import gcd,isqrt
from screen_angular_histories import search

def bits(x):
    a,b=1-x,x;word=[]
    for _ in range(66):
        assert a!=b
        if a>b:word.append(1);a-=b
        else:word.append(0);b-=a
    return word

def main():
    region=(F(13971,16384),F(6993,8192))
    stats,allowed=search(F(49,400),region,82,10000)
    assert len(allowed)<10000
    lo=min(row[1] for row in allowed);hi=max(row[2] for row in allowed)
    assert (lo,hi)==(F(2085425337960,2443227759287),F(1811052223353,2121779660519))
    digits=bits(lo);assert digits==bits(hi)
    N=1<<67;A=1+2*sum(bit<<i for i,bit in enumerate(digits))
    assert A==4760450081321191489
    u=2147483647;v=69273665
    assert u*A+v==69273666*N
    threshold=9689446214675
    cases=[];near=[]
    for m in range(1,20):
        l=400*m*N//(41*u+400*v)+1
        h=(400*m*N-1)//(39*u+400*v)
        r0=(m*N*pow(v,-1,u))%u
        for r in range(l+(r0-l)%u,h+1,u):
            e=(m*N-v*r)//u
            assert (e-A*r)%N==0 and 39*r<400*e<41*r
            k=(r*r).bit_length()-1
            P=1<<k
            if 121*P<100*r*r and 50*r*r<63*P:
                near.append(m)
                if 49*P<=400*r*e and 8*r*e<P and r%2 and gcd(r,e)==1:
                    cases.append((r,e,k))
    assert set(near)=={13,19}
    assert min(cases)==(threshold,993107282131,86)
    assert 41*u+400*v==115756295527 and 400*20*N>(41*u+400*v)*threshold
    print(f'Replayed {stats["nodes"]} angular nodes with exact rational arithmetic and {len(allowed)} remaining depth-82 intervals. All share 66 bits. The first integer pair meeting the modular, scale and displacement bounds has r={threshold:,}.')
if __name__=='__main__':main()
