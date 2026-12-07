import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData5881x2784 : List ℕ := [9176995945903,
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
107]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited5881x2784 : pairBand ⟨5881,102399918292⟩ 2784 pairData5881x2784=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion5881x2784 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 22273≤q) (hi : q<22585) : ExcludesPrime (5881*q) := by
  apply in_pair_band audited5881x2784 (by change Nat.Prime 5881; norm_num) prime mod (by omega)
  change q/8<2784+39
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
