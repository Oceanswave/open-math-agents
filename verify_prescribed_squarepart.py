from fractions import Fraction
from math import prod, gcd


def check():
    data=((17,3),(73993169,2),(338837713,2))
    rate=prod(Fraction(4*(p-1),p**e*(p+1)) for p,e in data)
    adjustment=prod(1-Fraction(4,p*(p+1)) for p,_ in data)
    multiple=rate/adjustment
    assert multiple==Fraction(3209174495840206848,171935246120855614605921930848232254851171468510689031)
    lower=multiple*Fraction(9816603,10**7)
    upper=multiple*Fraction(9816644,10**7)
    assert Fraction(18322707,10**42)<lower<upper<Fraction(18322784,10**42)
    base=prod(p**e for p,e in data)
    t=858813503643924871898517336921121
    assert 201265570107674**4+226935841296489503**4==base*t
    assert gcd(t,base)==gcd(201265570107674,226935841296489503)==1
    print('Exact profile multiplier, directed positive density and a nontrivial primitive example verified.')


if __name__=='__main__':
    check()

