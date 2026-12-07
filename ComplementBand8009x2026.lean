import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData8009x2026 : List ℕ := [3,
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
11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited8009x2026 : pairBand ⟨8009,400403141358⟩ 2026 pairData8009x2026=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion8009x2026 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 16209≤q) (hi : q<16585) : ExcludesPrime (8009*q) := by
  apply in_pair_band audited8009x2026 (by change Nat.Prime 8009; norm_num) prime mod (by omega)
  change q/8<2026+47
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
