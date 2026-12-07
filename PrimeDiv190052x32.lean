import PrimeFactorBound
namespace PowerfulEuclid.PrimeFactorBound
def data190052 : List ℕ := [3354642570105242055,
5,
3,
13,
7,
3,
5,
2244876584281817159,
3,
59,
11,
3,
19,
139,
3,
3221485415516093864,
5,
3,
7,
503,
3,
5,
349,
3,
43,
7,
3,
17,
113,
3,
269,
5]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem checked190052 : band 5687575723 190052 data190052=true := by decide +kernel
theorem excludes190052 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1520417≤p) (hi : p<1520673) : Excludes 5687575723 p := by
  apply in_band checked190052 prime (by omega) mod (by omega)
  change p/8 < 190052+32
  omega
end PowerfulEuclid.PrimeFactorBound
