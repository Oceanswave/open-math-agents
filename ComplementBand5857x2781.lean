import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData5857x2781 : List ℕ := [19,
3,
5,
9176995945903,
3,
31,
11,
3,
53,
13,
3,
7,
5,
3,
59,
3715870978963,
3,
5,
7,
3,
2999056240487,
29,
3,
10488186098745,
2565394187090,
3,
17,
5,
3,
7192701844140,
43,
3,
5,
47,
3,
13,
31,
3,
19,
7,
3,
107,
5,
3,
97,
23,
3,
5,
13,
3,
11,
139,
3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited5857x2781 : pairBand ⟨5857,21919236902⟩ 2781 pairData5857x2781=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion5857x2781 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 22249≤q) (hi : q<22673) : ExcludesPrime (5857*q) := by
  apply in_pair_band audited5857x2781 (by change Nat.Prime 5857; norm_num) prime mod (by omega)
  change q/8<2781+53
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
