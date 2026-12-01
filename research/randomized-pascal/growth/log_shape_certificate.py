"""Exact scalar certificate for compensated logarithmic mass growth at bias 39/100."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

COEFFICIENT = Q(319, 500)
DRIFT = Q(1, 2500)
DEPTH = 20
UNITS = 10**10

@lru_cache(None)
def log_lower(x):
    """Lower round the atanh series for log(x), including its signed tail."""
    v = (x - 1) / (x + 1)
    terms = 72
    first = 2 * sum(v**(2*i+1)/(2*i+1) for i in range(terms))
    tail = 2 * abs(v)**(2*terms+1) / ((2*terms+1)*(1-v*v))
    return Q((UNITS * (first - (tail if v < 0 else 0))).__floor__(), UNITS)

def flat_log(k, p):
    return sum(comb(k,j)*p**j*(1-p)**(k-j)*log_lower(Q(2*(j+1),k+1))
               for j in range(k+1))

def quadratic_min(a,b,c,lo,hi):
    values = [(a*x+b)*x+c for x in (lo,hi)]
    if a>0 and lo < -b/(2*a) < hi:
        values.append(c-b*b/(4*a))
    return min(values)

def certify(p, hi):
    """Use monotonicity of binomial successes and enclose the variation denominator."""
    c = COEFFICIENT
    numer = p*(1-p)
    den = 2*(1-p)
    def check(lo,up,offset,slope):
        # [offset+slope*t+c*(numer*(1-t)/(hi+den*t)-t)-DRIFT]*(hi+den*t)
        slope -= c
        offset -= DRIFT
        return quadratic_min(slope*den, offset*den+slope*hi-c*numer,
                             offset*hi+c*numer,lo,up)
    lows = [flat_log(k,p) for k in range(DEPTH+1)]
    bounds = [check(0,Q(1,DEPTH+1),log_lower(2*p),0)]
    for k in range(DEPTH):
        lo,up=Q(1,k+2),Q(1,k+1)
        slope=(lows[k]-lows[k+1])/(up-lo)
        bounds.append(check(lo,up,lows[k+1]-slope*lo,slope))
    return min(bounds)

if __name__=='__main__':
    minimum = 1
    for i in range(3900,5000,5):
        value=certify(Q(i,10000),Q(i+5,10000))
        if value <= 0:
            raise ArithmeticError((i,float(value)))
        minimum=min(minimum,value)
    print('220 bias intervals, 21 shape intervals each, all 4620 quadratic minima positive')
    print('uniform log drift', DRIFT,'compensator',COEFFICIENT)
    print('minimum cleared-denominator margin >',Q((minimum*10**8).__floor__(),10**8))
