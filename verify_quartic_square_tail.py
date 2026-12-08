from math import gcd, isqrt


def primes_to(n):
    sieve = bytearray([1])*(n+1)
    sieve[:2] = bytes(2)
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i in range(n+1) if sieve[i]]


def check():
    primes = primes_to(2*45**2)
    local = checks = 0
    for H in [1,4,9,16,24,36,45]:
        pairs = [(x,y,x**4+y**4) for x in range(1,H+1) for y in range(1,H+1) if gcd(x,y)==1]
        bad_by_prime = {}
        for p in primes:
            if p>2*H**2:
                break
            q=p*p
            directions = {}
            bad=set()
            for x,y,val in pairs:
                if val%q:
                    continue
                r = x*pow(y,-1,q)%q
                assert (pow(r,4,q)+1)%q==0
                if q>H**2:
                    assert r not in directions
                directions[r]=(x,y)
                bad.add((x,y))
            assert len(directions)<=4
            assert len(bad)<=4 if p>H else len(bad)<=4*H*(H//q+1)
            bad_by_prime[p]=bad
            local+=1
        for B in [1,3,7,16,17,23,41]:
            errors=set().union(*(s for p,s in bad_by_prime.items() if p>B))
            bound=(4*H**2 + B*(4*H*sum(p<=H for p in primes)+4*len(bad_by_prime)))
            assert len(errors)*B<=bound
            checks+=1
    print(f'Checked {local} prime-square counts and direction bounds and {checks} total tail inequalities.')


if __name__=='__main__':
    check()

