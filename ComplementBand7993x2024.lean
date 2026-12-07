import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData7993x2024 : List ℕ := [1858395324141,
17,
3,
3427118649659,
5,
3,
109,
778117884277,
3,
5,
42355736793,
3,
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
3,
360408136151,
41,
3,
7,
5,
3,
1357220244262,
11,
3,
5,
7,
3,
1887011447741,
23,
3,
2115964991323,
3365534864271,
3,
11,
5,
3,
13,
17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited7993x2024 : pairBand ⟨7993,49839873574⟩ 2024 pairData7993x2024=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion7993x2024 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 16193≤q) (hi : q<16617) : ExcludesPrime (7993*q) := by
  apply in_pair_band audited7993x2024 (by change Nat.Prime 7993; norm_num) prime mod (by omega)
  change q/8<2024+53
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
