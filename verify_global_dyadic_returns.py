"""Independent exhaustive check of the whole-interval formulas through exponent 16."""
from fractions import Fraction
from verify_displacement_numerators import birth, question, stern

BASIC = {(2, 1), (3, 3), (4, 7), (6, 27)}
FINITE_RETURNS = {(5, 13), (6, 27), (10, 431), (11, 861), (15, 13775), (17, 55099)}
PURE = {(2, 1): 3, (3, 3): 4, (4, 7): 6, (6, 27): 9}

def main():
    total = 0
    pure = []
    near = 0
    half = []
    for n in range(2, 17):
        M = 1 << n
        for j in range(1, M, 2):
            total += 1
            u = min(j, M-j)
            folded = (n, u)
            p, N = question(j, M)
            assert N > n
            D = abs(p - (j << (N-n)))
            assert D & 1
            S = Fraction(D, 1 << (N-n))
            residual = j*stern(M-j) - (M-j)*stern(j)
            assert (abs(residual) == 1) == (D == 1)
            assert (D == 1) == (folded in BASIC) == (D <= 1 << (2*n//5))
            if D == 1:
                pure.append((n, j, N))
                assert PURE[folded] == N
            assert (S < 1) == (u == 1 or 2*(u+1) == M or folded in FINITE_RETURNS)
            if S < 1:
                near += 1
                assert abs(residual) == stern(D)
            if S < Fraction(1,2):
                half.append((n,j,S))
                if n >= 9:
                    i = j//2
                    K = M//2
                    assert 5*K < 12*i and 7*(i+1) < 3*K or 4*K < 7*i and 12*(i+1) < 7*K
            U,V = birth(n,j)
            assert (S < Fraction(1,2)) == (U < 2*V and V < 2*U)
            assert S >= Fraction(1,8)
    assert len(pure) == 8
    assert half == [(4,7,Fraction(1,4)),(4,9,Fraction(1,4)),(6,27,Fraction(1,8)),(6,37,Fraction(1,8))]
    print(f'{total:,} proper reduced dyadics tested. {near} normalized displacements below one.')
    print('Pure steps (n, j, displacement exponent)', pure)
    print('Steps below half', half)

if __name__ == '__main__':
    main()

