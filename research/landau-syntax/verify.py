"""Exhaustive two-point check for the arithmetic terms in MathOverflow 498138.

Run with Python 3. No packages, pruning rules, or random choices are needed.
"""
POINT = (1413, 1140, 360, 18003)
LIMIT = 14


def possible_signatures(limit):
    # Entry n contains exactly the pairs (value at POINT, value at the origin)
    # attainable with n symbols. The four variables and zero each cost one.
    table = [set(), {(0, 0), *((value, 0) for value in POINT)}]
    for n in range(2, limit + 1):
        signatures = {(value + 1, origin + 1) for value, origin in table[n - 1]}
        for left_size in range(1, (n - 1) // 2 + 1):
            right_size = n - 1 - left_size
            for a, b in table[left_size]:
                for c, d in table[right_size]:
                    signatures.add((a + c, b + d))
                    signatures.add((a * c, b * d))
        table.append(signatures)
        print(n, len(signatures), flush=True)
    return table


def main():
    x, y, u, v = POINT
    if (x + y) ** 2 + 1 != (u + 2) * (v + 2):
        raise ValueError("The selected point must satisfy the Landau equality.")
    table = possible_signatures(LIMIT - 1)
    for small in range(1, LIMIT // 2 + 1):
        constants = {}
        for value, origin in table[small]:
            if value in constants and constants[value] != origin:
                raise AssertionError((small, small, value, origin, constants[value]))
            constants[value] = origin
        for large in range(small, LIMIT - small + 1):
            for value, origin in table[large]:
                if value in constants and constants[value] != origin:
                    raise AssertionError((small, large, value, origin, constants[value]))
    print('All pairs of terms of total size at most 14 pass the two-point check.')


if __name__ == '__main__':
    main()
