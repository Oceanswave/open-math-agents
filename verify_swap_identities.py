"""Independent exact checks of the two-swap identity and the two return loops at a central word."""
from fractions import Fraction
from itertools import product
from random import Random
from farey_return_directive import directive


def read(w):
    a,b,c,d=1,0,0,1
    for x in w:
        if x=='0':
            b,d=a+b,c+d
        else:
            a,c=a+b,c+d
    return a,b,c,d


def act(M,u):
    a,b,c,d=M
    x,y=u
    return a*x+b*y,c*x+d*y


def pair(p,u):
    return sum(i*j for i,j in zip(p,u))


def E(u):
    x,y=u
    return x*x+3*x*y+y*y


def K(row,u,M):
    return Fraction(pair(row,act(read('01'),u))*pair(row,act(read('10'),u)),M*E(u))


def tests():
    rng=Random(8732)
    for _ in range(180):
        L=rng.randint(4,64)
        t=''.join(rng.choice('01') for _ in range(L))
        w=t+t[::-1]
        S,T=rng.choice([('01','10'),('10','01')])
        u=(rng.randint(1,11),rng.randint(1,11))
        p=(rng.randint(1,11),rng.randint(1,11))
        a,b,c,d=read(S+w)
        new=(p[0]*a+p[1]*c,p[0]*b+p[1]*d)
        v=act(read(w+T),u)
        D=2**(len(w)+2)
        ratio=K(new,u,D)/K(p,v,1)
        expect=Fraction(E(v)*pair(p,act(read(S+w+S),u)),D*E(u)*pair(p,act(read(T+w+T),u)))
        assert expect==ratio
        mirror=(u[1],u[0])
        assert pair(mirror,act(read(S+w+S),u))==pair(mirror,act(read(T+w+T),u))
    seen=0
    for m,n,i,j,up in directive(1000):
        L=m+n;k=i+j
        if L>1100:
            break
        v=''.join('0' if (t+1)*k//L>t*k//L else '1' for t in range(1,L-1))
        def upper(h):
            return (h*i-1)//m
        def lower(h):
            return h*j//n
        def mediant(h):
            return h*k//L
        for f,size,letter in [(upper,m,'0'),(lower,n,'1')]:
            seq=''.join('0' if f(t+1)>f(t) else '1' for t in range(2*L+size))
            assert seq[1:L-1]==v and seq[0]==seq[L-1]==letter
            assert seq.find(v,2)==size+1
        seq=''.join('0' if mediant(t+1)>mediant(t) else '1' for t in range(3*L))
        hits=[t for t in range(1,L+1) if seq.startswith(v,t)]
        assert len(hits)==2 and sorted([hits[1]-hits[0],L+hits[0]-hits[1]])==sorted([m,n])
        seen+=1
    print(f'180 rational swap tests and {seen} exact pairs of central return loops verified.')


if __name__=='__main__':
    tests()

