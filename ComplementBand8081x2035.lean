import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData8081x2035 : List ℕ := [3,
7,
43,
3,
11,
19,
3,
17,
5,
3,
4170237949615,
482756483969,
3,
5,
13,
3,
61,
218200412286,
3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited8081x2035 : pairBand ⟨8081,279498215048⟩ 2035 pairData8081x2035=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion8081x2035 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 16281≤q) (hi : q<16433) : ExcludesPrime (8081*q) := by
  apply in_pair_band audited8081x2035 (by change Nat.Prime 8081; norm_num) prime mod (by omega)
  change q/8<2035+19
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
