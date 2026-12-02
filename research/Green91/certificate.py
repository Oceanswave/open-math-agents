"""Certificate for MSS (arXiv:2305.03543), Appendix B, Claims B.19--B.21.
Run with Python and python-flint 0.9.0. All inputs are exact rationals or
outward-rounded enclosures, including the endpoints of the parameter cells.
"""
from flint import arb, ctx, fmpq

ctx.prec = 128
pi = arb.pi()
gamma = fmpq(2484195, 10**7)


def hull(a, b):
    return arb(a).union(arb(b))


def probability(beta, t):
    # Claim B.6. The signed integral from 0 to rho is enclosed by
    # rho times the interval range of the integrand on the entire path.
    rho = 2 * beta - 1
    x = arb(0).union(rho)
    weight = (-2 * t**2 / (1 + x)).exp() / (1 - x**2).sqrt()
    return (t.erfc()/2)**2 + rho * weight / (2 * pi)


def verify(label, enclosure, lo, hi):
    print(label, enclosure.lower().str(12), enclosure.upper().str(12))
    if not (arb(fmpq(lo)) < enclosure and enclosure < arb(fmpq(hi))):
        raise ArithmeticError(label)


def certificate():
    estimates = {}
    for i in range(10):
        b = hull(fmpq(495+i, 1000), fmpq(496+i, 1000))
        for j in range(10):
            t = hull(gamma+fmpq(-450+j, 1000), gamma+fmpq(-449+j, 1000))
            f = probability(b, t)
            db = (-t**2 / b).exp() / (2*pi*(b*(1-b)).sqrt())
            dbb = db * (t**2/b**2 + (2*b-1)/(2*b*(1-b)))
            da = -(-t**2).exp()*(t*((1-b)/b).sqrt()).erfc()/pi.sqrt()
            dab = -2*t*db/b
            # F2's two nonentropic beta-dependent summands are
            # 2 b log f(b,a) and its reflection b -> 1-b.
            hbb = 2*((2*db+b*dbb)/f - b*(db/f)**2)
            hab = 2*(da/f+b*(dab/f-da*db/f**2))
            for key, val in [('f',f), ('db',db), ('combo',b*dbb+2*db),
                             ('hbb',hbb), ('hab',hab)]:
                estimates[key] = estimates[key].union(val) if key in estimates else val
    verify('B.19 f', estimates['f'], '36544/100000','37761/100000')
    verify('B.20 f_beta', estimates['db'], '2780/10000','3110/10000')
    verify('B.21 beta*f_betabeta+2*f_beta', estimates['combo'], '0','630/1000')
    # Entropy contributes -2/(b*(1-b)) <= -8 to F_beta,beta.
    verify('F_beta,beta (upper endpoint only)', -8+2*estimates['hbb'], '-10','-215/100')
    verify('mixed derivative (reflection changes sign)', estimates['hab'], '-205/100','205/100')


if __name__ == '__main__':
    certificate()
