"""Count points on y²=x³−4x and invert each good Euler factor two ways."""
from math import gcd,isqrt

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def main():
    prime_checks=powers=0
    local={2:[1]+[0]*10}
    for p in range(3,200):
        if not prime(p):continue
        squares=[sum(1 for y in range(p) if y*y%p==t) for t in range(p)]
        points=1+sum(squares[(x**3-4*x)%p] for x in range(p))
        ap=p+1-points
        assert points<=p*p+1 and abs(ap)<=p*p
        coeff=[1,ap]
        for e in range(2,11):coeff.append(ap*coeff[-1]-p*coeff[-2])
        product=[sum(c*coeff[n-j] for j,c in enumerate([1,-ap,p]) if j<=n) for n in range(11)]
        assert product==[1]+[0]*10
        assert all(abs(a)<=(p**e)**3 for e,a in enumerate(coeff))
        local[p]=coeff
        prime_checks+=1;powers+=10
    def a(n):
        coefficients=[]
        for p,v in local.items():
            e=0
            while n%p==0:n//=p;e+=1
            if e:coefficients.append(v[e])
        assert n==1
        from math import prod
        return prod(coefficients)
    assert [a(n) for n in range(1,20)]==[1,0,0,0,2,0,0,0,-3,0,0,0,-6,0,0,0,2,0,0]
    tests=0
    for u in range(1,40):
        for v in range(1,40):
            if gcd(u,v)==1:
                assert a(u*v)==a(u)*a(v)
                tests+=1
    print(f'{prime_checks} odd-prime point counts, {powers} prime-power coefficients and {tests} coprime product checks.')
if __name__=='__main__':main()

