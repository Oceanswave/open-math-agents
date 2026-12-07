"""Check the forced binary prefix, block scores, and finite continuation counts."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from verify_rational_jumps import lean_cell

ROOT = Path(__file__).resolve().parent

def gain(i):
    a, b, c, d = 1, 0, 0, 1
    for bit in format(i, "06b"):
        if bit == "0":
            c, d = a+c, b+d
        else:
            a, b = a+c, b+d
    return 4*b*c+1

def children(M, b, d):
    return ((2*M, b, b+d), (2*M, b+d, d))

@lru_cache(None)
def unsafe(M, b, d, k):
    if b*d <= 6*M:
        return 1 << k
    if k == 0:
        return 0
    return sum(unsafe(*s, k-1) for s in children(M,b,d))

def independent_count(M, b, d, k):
    count = 0
    for i in range(1 << k):
        scale, left, right = M, b, d
        found = left*right <= 6*scale
        for shift in reversed(range(k)):
            scale *= 2
            if (i >> shift) & 1:
                left += right
            else:
                right += left
            found |= left*right <= 6*scale
        count += found
    return count

def main():
    a,b,c,d,_,_=lean_cell(ROOT/"GapJump3000000.lean")
    n=3_429_736
    word=(a << n)//b
    assert b*word < (a << n) and (c << n) < (word+1)*d
    assert (a << (n+1))//b+1 == (c << (n+1))//d
    bits=format(word, f"0{n}b")
    assert bits.startswith((ROOT/"signed-digits-3000000.txt").read_text().strip())
    assert b*d > 6 << (3_000_000+429_734)
    scores=[(gain(i)**8).bit_length()-1 for i in range(64)]
    assert sum(scores)>3100
    ones=0
    runs=0
    old=""
    for i,bit in enumerate(bits,1):
        ones+=int(bit=="1")
        runs+=int(bit!=old)
        old=bit
        if i>=256:
            assert 9*i < 50*min(ones,i-ones)
        if i>=417:
            assert 2*i < 9*runs
    tail=bits[3_000_000:]
    total=0
    margin=3_437_832
    least=margin
    for m,j in enumerate(range(0,len(tail)-5,6),1):
        total+=scores[int(tail[j:j+6],2)]
        least=min(least,margin+total-48*m)
    assert least>0
    tests=0
    for M in (1,2,4,8):
        for b in range(1,9):
            for d in range(1,9):
                for k in (0,3,6):
                    count=unsafe(M,b,d,k)
                    assert count==independent_count(M,b,d,k)
                    assert count*b*d<=6*M*(1<<k)
                    tests+=1
    print(f"{n:,} common digits, SHA-256 {sha256(bits.encode()).hexdigest()}.")
    print(f"{ones:,} ones, {n-ones:,} zeros, {runs:,} runs. Checked every eligible prefix.")
    print(f"Six-bit score sum {sum(scores)}. Checked {len(tail)//6:,} tail blocks. Smallest score margin {least:,}.")
    print(f"Independently verified {tests:,} finite counts of words meeting a small-product cell.")
if __name__=="__main__":
    main()

