import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData8089x2036 : List ℕ := [7,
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
61]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited8089x2036 : pairBand ⟨8089,323975231182⟩ 2036 pairData8089x2036=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion8089x2036 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 16289≤q) (hi : q<16417) : ExcludesPrime (8089*q) := by
  apply in_pair_band audited8089x2036 (by change Nat.Prime 8089; norm_num) prime mod (by omega)
  change q/8<2036+16
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
