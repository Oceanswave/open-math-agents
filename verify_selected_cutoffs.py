"""Replay uniform six-digit area bounds directly from Christoffel traces."""


def check():
    m, n, a, b, z = 5, 6, 6, 7, 40
    hits = []
    missed = []
    checked = 0
    numerator_upper = numerator_lower = 1
    while m + n <= 100_000:
        length = m + n
        k = numerator_upper + numerator_lower
        scale = 1 << length
        expanding = z*z > scale
        parent = m if expanding else n
        # With A=4^j>4, exp(4/A) <= A/(A-4).
        # The larger eigenvalue squared belongs to (z^2-3,z^2-2).
        for j in range(2, length+3):
            area = 4**j
            if expanding:
                good = (z*z-3)*(area-4) > scale*area
            else:
                good = (z*z-2)*area < scale*(area-4)
            if good:
                break
        assert good
        h = 6*(j+1)
        if h+1 < parent:
            hits.append((length,h+1))
        else:
            missed.append(length)
        if length <= 4000:
            zeros = (i*k//length for i in range(length+1))
            counts = list(zeros)
            word = [counts[i+1]==counts[i] for i in range(length)]
            assert word[0] and not word[-1] and word[1:-1]==word[-2:0:-1]
            row = (1,0,0,1)
            for digit in word:
                u,v,w,y = row
                row = (u+v,v,w+y,y) if digit else (u,u+v,w,w+y)
            assert row[0]+row[3]==z
        if expanding:
            m, a, z = length, z, b*z-a
            numerator_upper = k
        else:
            n, b, z = length, z, a*z-b
            numerator_lower = k
        checked += 1
    assert hits and hits[-1][0]>50_000
    print(f'{checked} stages. The uniform area estimate certifies an additive cutoff at {len(hits)} stages, through length {hits[-1][0]}.')
    print(f'Largest additive cost {max(h for _,h in hits)}. Cumulative cost on qualifying stages {sum(h for _,h in hits)}. Other lengths {missed}.')


if __name__=='__main__':
    check()

