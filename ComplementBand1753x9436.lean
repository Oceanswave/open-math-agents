import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData1753x9436 : List ℕ := [3,
17,
5,
3,
255865339408784,
47,
3,
5,
289421646393610,
3,
13,
225975319906118,
3,
7,
19,
3,
133501185646958,
5,
3,
118881248234795,
7,
3,
5,
13,
3,
118355371502803,
59,
3,
11,
115020321617383,
3,
53,
5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited1753x9436 : pairBand ⟨1753,4672292126⟩ 9436 pairData1753x9436=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion1753x9436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 75489≤q) (hi : q<75753) : ExcludesPrime (1753*q) := by
  apply in_pair_band audited1753x9436 (by change Nat.Prime 1753; norm_num) prime mod (by omega)
  change q/8<9436+33
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
