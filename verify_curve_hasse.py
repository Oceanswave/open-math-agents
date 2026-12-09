"""Replay the quartic Jacobi trace formula with exact Gaussian integer pairs."""
from math import isqrt
from verify_arithmetic_curve_coefficients import coefficients, sieve

def jacobi(p, logs, power):
    real, imag = 0, 0
    for x in range(2, p):
        exponent = (power * logs[x] + 2 * logs[(1-x) % p]) % 4
        r, i = ((1,0),(0,1),(-1,0),(0,-1))[exponent]
        real += r
        imag += i
    return real, imag

def main():
    limit = 4096
    values = coefficients(limit)
    primes, spf = sieve(limit)
    split = 0
    for p in primes:
        assert values[p]**2 <= 4*p
        if p % 4 != 1:
            continue
        factors = set()
        k = p-1
        while k > 1:
            factors.add(spf[k])
            k //= spf[k]
        g = next(g for g in range(2,p) if all(pow(g,(p-1)//q,p) != 1 for q in factors))
        logs = {pow(g,i,p):i for i in range(p-1)}
        r, i = jacobi(p,logs,1)
        s, j = jacobi(p,logs,3)
        assert (r,i) == (s,-j) and r*r+i*i == p
        assert values[p] == -((-1)**(logs[-8%p]%2))*(r+s)
        split += 1
    for n in range(1,limit+1):
        divisors = sum(1+(d*d != n) for d in range(1,isqrt(n)+1) if n%d == 0)
        assert values[n]**2 <= n*divisors**2
    print(f'Exact Jacobi sums checked at {split} split primes. Prime bounds checked at {len(primes)} primes and divisor bounds at {limit} indices.')
if __name__ == '__main__':
    main()
