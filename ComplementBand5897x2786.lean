import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData5897x2786 : List ℕ := [31,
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
47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited5897x2786 : pairBand ⟨5897,102935648951⟩ 2786 pairData5897x2786=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion5897x2786 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 22289≤q) (hi : q<22521) : ExcludesPrime (5897*q) := by
  apply in_pair_band audited5897x2786 (by change Nat.Prime 5897; norm_num) prime mod (by omega)
  change q/8<2786+29
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
