"""Test polynomial Farey height amplification on adversarial binary words with bounded runs."""
from random import Random
rng=Random(121571)
samples=0
for k in (2,3,4,5,7):
    for _ in range(30):
        bits=[rng.randrange(2)]
        while len(bits)<12_000:
            n=len(bits)
            limit=max(1, (k-1)*n//2)
            size=rng.choice((1,2,max(1,limit//4),limit))
            bits.extend([1-bits[-1]]*size)
        A,B=1,1
        heights=[1]
        for bit in bits[:12_000]:
            if bit:A+=B
            else:B+=A
            heights.append(min(A,B))
        for n in range(1,12_001//(3*k)):
            assert len(set(bits[3*n:3*k*n]))==2
            assert heights[3*k*n]>=n*heights[n]
            samples+=1
print(f'{samples:,} exact denominator growth comparisons.')

