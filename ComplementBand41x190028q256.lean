import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData41x190028q256 : List ℕ := [5,
11,
3,
197,
439,
3,
1229,
7,
3,
67,
5,
3,
11,
2852093164535216465,
3,
5,
101,
3,
23,
293,
3,
7,
1412717714890379034,
3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited41x190028q256 : pairBand ⟨41,22629⟩ 190028 pairData41x190028q256=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion41x190028q256 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1520225≤q) (hi : q<1520417) : ExcludesPrime (41*q) := by
  apply in_pair_band audited41x190028q256 (by decide) prime mod (by omega)
  change q/8<190028+24
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
