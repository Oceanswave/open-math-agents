"""Verify the extension from the 2,000,005-bit certificate through 3,000,000 bits."""
from hashlib import sha256
from pathlib import Path
from verify_rational_jumps import advance, lean_cell

ROOT = Path(__file__).resolve().parent
data = (ROOT / "signed-digits-3000000.txt").read_bytes()
assert sha256(data).hexdigest() == "95af7b61b7a04e815300b4493c07ee884ff9024242231a9c0506207398ed2b7b"
bits = data.decode("ascii").strip()
assert len(bits) == 3_000_000 and set(bits) == {"0", "1"}
assert bits.startswith((ROOT / "binary-digits.txt").read_text().strip())
old = 2_000_005
cell = lean_cell(ROOT / f"GapJump{old}.lean")
for end in (2_200_005, 2_420_005, 2_662_005, 2_928_205, 3_000_000):
    a, b, c, d, _, _ = cell
    cell = advance(cell, bits[old:end])
    assert cell == lean_cell(ROOT / f"GapJump{end}.lean")
    _, _, _, _, j, m = cell
    denom = (b + d) ** 2
    assert (m*a - j*b)*denom > m*b
    assert ((j+1)*d - m*c)*denom > m*d
    old = end
a, b, c, d, j, m = cell
assert format(j, "03000000b") == bits
assert b*c - a*d == 1 and m == 1 << 3_000_000
assert (b + d).bit_length() == 1_714_870 and b + d > 1 << 1_714_869
print("Verified five further jumps, all 3,000,000 digits, and the 2^1,714,869 denominator bound.")

