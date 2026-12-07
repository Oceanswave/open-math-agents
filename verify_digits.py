"""Check the readable binary expansion against the integer in the Lean certificate."""
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root / "TwoMillionPrefix.lean").read_text()
limbs = source.split("def indexTwoMillion : ℕ := natLimbs [", 1)[1].split("]", 1)[0]
value = 0
for literal in limbs.split(","):
    limb = int(literal.strip(), 16)
    assert 0 <= limb < 2**8192
    value = (value << 8192) + limb
assert value < 2**2_000_000
prefix = (13 << 2_000_000) + value
digits = (root / "binary-digits.txt").read_bytes()
assert digits == format(prefix, "02000005b").encode("ascii") + b"\n"
print(f"Checked all {len(digits) - 1:,} binary digits against the Lean integer.")
