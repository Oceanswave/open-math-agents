"""Check consecutive return thresholds without expanding the second image."""
from fractions import Fraction
from verify_displacement_numerators import question, stern

def prefix(p, q, bits):
    """Return floor(2**bits F(p/q)) and whether it is an exact grid point."""
    if p == 0:
        return 0, True
    if p == q:
        return 1 << bits, True
    a, b = q-p, p
    word = 0
    while a != b and bits:
        if a > b:
            count = min(bits,(a-1)//b)
            word <<= count
            a -= count*b
        else:
            count = min(bits,(b-1)//a)
            word = ((word+1) << count)-1
            b -= count*a
        bits -= count
    if not bits:
        return word, False
    return ((word*2+1) << (bits-1)), True

def main():
    count = tests = returns = stern_checks = 0
    for n in range(2,13):
        M = 1 << n
        for j in range(1,M,2):
            count += 1
            P,N = question(j,M)
            Q = 1 << N
            signed = P-(j << (N-n))
            D = abs(signed)
            S = Fraction(M*D,Q)
            # Right parent has j*d=-1 mod M; the left parent has j*d=1 mod M.
            d = ((-1 if signed > 0 else 1)*pow(j,-1,M)) % M
            assert 0 < d < M and d % 2
            for k in (0,1,2,7,19):
                rank, exact = prefix(P,Q,N+k)
                center = P << k
                actual = (rank > center-1 or rank == center-1 and not exact) and rank < center+1
                arithmetic = (d+k*M)*M*D < Q
                assert actual == arithmetic
                tests += 1
                if k == 0:
                    assert actual == (j == 1 or j == M-1)
                    if actual:
                        assert S < 1
                        returns += 1
            if N <= 15:
                p2,n2 = question(P,Q)
                d2 = abs(p2-(P << (n2-N)))
                assert d2 != 1
                if d2 <= 1 << (n2-N):
                    assert stern(d2) == M*D and d2 % 3 == 0
                    stern_checks += 1
    print(f'{count:,} starting dyadics, {tests:,} two-step threshold comparisons, '
          f'{returns} second returns and {stern_checks} independently expanded Stern identities.')

if __name__ == '__main__':
    main()

