"""Independently replay the finite budgets against the explicit smooth bound."""
from bisect import bisect_left
from decimal import Decimal as D, localcontext

samples = set(range(1,8193))
fib = [1,2]  # F_2, F_3
while fib[-1].bit_length() <= 1024:
    fib.append(fib[-1]+fib[-2])
for k in range(1,1025):
    samples.update((2**k-1, 2**k, 2**k+1))
for v in fib[:-1]:
    samples.update((max(1,v-1),v,v+1))

with localcontext() as ctx:
    ctx.prec = 50
    l2 = D(2).ln()
    lp = ((1+D(5).sqrt())/2).ln()
    K = 2/l2-1/lp
    prior = 2*(2*lp/l2-1)/l2
    assert D('.807303160542899') < K < D('.807303160542901')
    assert D('1.12092738211069') < prior < D('1.12092738211071')
    for q in sorted(samples):
        depth = bisect_left(fib,q)
        m = max(0,2*q.bit_length()-depth)
        age = m + 2*(m+4).bit_length()+4
        assert q*q*(age+1)*(age+2) <= 2**(depth+age)
        x = K*D(q).ln()
        assert D(age+4) <= x+2*(x+7).ln()/l2+13
    print(len(samples), 'denominators including both sides of binary and Fibonacci jumps')
    print('leading coefficients', K, prior)
