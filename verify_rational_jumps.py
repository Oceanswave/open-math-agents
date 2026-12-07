"""Recompute every published Stern–Brocot cell and diagonal margin with Python integers."""
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import re

from verify_separation import TERMINAL

ROOT = Path(__file__).resolve().parent

def product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h

def word(bits):
    stack = []
    for bit, group in groupby(bits):
        length = sum(1 for _ in group)
        matrix = (1, length, 0, 1) if bit == "0" else (1, 0, length, 1)
        level = 0
        while stack and stack[-1][0] == level:
            matrix = product(stack.pop()[1], matrix)
            level += 1
        stack.append((level, matrix))
    result = (1, 0, 0, 1)
    for _, matrix in stack:
        result = product(result, matrix)
    return result

def decode(text):
    if text.startswith("0x"):
        return int(text, 16)
    if text.startswith("(2^"):
        return 1 << int(text[3:-1])
    if not text.startswith("(limbs [") or not text.endswith("])"):
        raise ValueError("Unrecognized Lean numeral")
    total = 0
    for limb in text[8:-2].split(","):
        total = (total << 8192) + int(limb, 16)
    return total

def lean_cell(path):
    match = re.search(r"def cell[0-9]+ : Box:=⟨([^⟩]+)⟩", path.read_text())
    fields = re.findall(r"0x[0-9a-f]+|\(limbs \[[^\]]+\]\)|\(2\^[0-9]+\)", match[1])
    assert len(fields) == 6
    return tuple(map(decode, fields))

def advance(s, bits):
    a, b, c, d, j, m = s
    A, C, B, D = word(bits)
    v = 1 << len(bits)
    return a*A+c*B, b*A+d*B, a*C+c*D, b*C+d*D, j*v+int(bits, 2), m*v

def main():
    binary = (ROOT / "binary-digits.txt").read_bytes()
    assert sha256(binary).hexdigest() == "57b92341fd441b5132865128c99422cf351c7bb55ad2d40626e2255491e48a08"
    bits = binary.decode("ascii").strip()
    assert len(bits) == 2000005 and set(bits) == {"0", "1"}
    old = 8192
    cell = advance((0, 1, 1, 1, 0, 1), bits[:old])
    assert cell == TERMINAL
    endpoints = sorted(int(path.stem[7:]) for path in ROOT.glob("GapJump*.lean") if int(path.stem[7:]) <= 2_000_005)
    assert endpoints[0] == old and endpoints[-1] == len(bits)
    for end in endpoints[1:]:
        a, b, c, d, _, _ = cell
        cell = advance(cell, bits[old:end])
        assert cell == lean_cell(ROOT / f"GapJump{end}.lean")
        _, _, _, _, j, m = cell
        denominator = (b+d)**2
        assert (m*a-j*b)*denominator > m*b
        assert ((j+1)*d-m*c)*denominator > m*d
        old = end
    a, b, c, d, j, m = cell
    assert b*c-a*d == 1 and m == 1 << 2000005
    assert (b+d).bit_length() == 1143287 and b+d > 1 << 1143286
    print(f"Verified {len(endpoints)-1} jumps, 2,000,005 dyadic digits, and the 2^1,143,286 denominator bound.")

if __name__ == "__main__":
    main()

