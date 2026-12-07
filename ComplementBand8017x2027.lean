import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData8017x2027 : List ℕ := [3427118649659,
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
3365534864271]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited8017x2027 : pairBand ⟨8017,307326145980⟩ 2027 pairData8017x2027=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion8017x2027 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 16217≤q) (hi : q<16569) : ExcludesPrime (8017*q) := by
  apply in_pair_band audited8017x2027 (by change Nat.Prime 8017; norm_num) prime mod (by omega)
  change q/8<2027+44
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
