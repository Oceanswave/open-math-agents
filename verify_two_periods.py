"""Evaluate all binary palindromes up to the stated width using integer arithmetic."""
from itertools import product
from verify_swap_margin import matrix, multiply, enough

def verify(max_width=22):
    total = 0
    single_pass = 0
    for width in range(max_width + 1):
        for digits in product("01", repeat=(width + 1) // 2):
            half = "".join(digits)
            center = half + half[:width // 2][::-1]
            length = width + 2
            t, b, c, d = matrix(center + "01")
            trace = t + d
            a, b, c, d = matrix(center + "10")
            assert trace == a + d
            high = trace * trace >= (1 << length) + 4
            assert high != (trace * trace <= (1 << length) + 1)
            swap = "10" if high else "01"
            period = center + swap[::-1]
            W = matrix(period)
            H = multiply(W, W)
            assert H == matrix(period * 2)
            assert H[0] * H[3] - H[1] * H[2] == 1
            assert H[1] * H[2] == W[1] * W[2] * trace**2
            assert enough(trace, length, H[1] * H[2], high)
            context = period * 2
            forbidden = context[::-1] + swap + center + swap[::-1] + context
            assert len(forbidden) == 5 * width + 12
            single_pass += enough(trace, length, W[1] * W[2], high)
            total += 1
    return total, single_pass
if __name__ == "__main__":
    count, single = verify()
    print(f"{count} palindromes through width 22. One period passes the integer margin on {single}; two periods pass on all {count}.")

