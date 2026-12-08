from math import isqrt


def root_bounds(t, scale):
    lower = (t*scale + isqrt((t*t - 4)*scale*scale)) // 2
    return lower, lower+1


def check():
    a, b, z, m, n = 6, 7, 40, 5, 6
    stages = determinant_checks = 0
    while m+n <= 8192:
        length = m+n
        scale = 1 << (length+48)
        al, ah = root_bounds(a, scale)
        bl, bh = root_bounds(b, scale)
        el, eh = root_bounds(z, scale)
        assert a*a + b*b + z*z - a*b*z == 5
        assert al**2 > (1 << m)*scale**2
        assert 2*bl**2 > (1 << n)*scale**2 and bh**2 < (1 << n)*scale**2
        assert el*scale > ah*bh
        assert eh**2*scale**2 - al**2*bl**2 < 6*scale**4
        assert 2*al**2*bl**2 > (1 << length)*scale**4
        if length <= 635:
            # D = n log(A) - m log(B). Bound exp(D-D0) by two rationals.
            a0l, a0h = root_bounds(6, scale)
            b0l, b0h = root_bounds(7, scale)
            lo_num = al**n*b0l**5*scale**(m+6)
            lo_den = bh**m*a0h**6*scale**(n+5)
            hi_num = ah**n*b0h**5*scale**(m+6)
            hi_den = bl**m*a0l**6*scale**(n+5)
            assert 137*lo_num > 128*lo_den and 128*hi_num < 137*hi_den
            determinant_checks += 1
        if z*z < 1 << length:
            n, b, z = length, z, a*z-b
        else:
            m, a, z = length, z, b*z-a
        stages += 1
    print(f'Checked exact root enclosures through {stages} stages and determinant ratios at {determinant_checks} stages.')


if __name__ == '__main__':
    check()

