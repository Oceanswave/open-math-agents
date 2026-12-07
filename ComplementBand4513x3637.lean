import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three
def pairData4513x3637 : List ℕ := [3,
5,
7,
3,
15815004961740,
19579325911295,
3,
10720619276196,
11,
3,
163,
5,
3,
23614856135276,
16865025052481,
3,
5,
23,
3,
11,
17,
3,
73,
7,
3,
5265352076753,
5,
3,
109,
139,
3,
5,
149,
3,
43,
29,
3,
7,
5381617779365,
3,
23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem audited4513x3637 : pairBand ⟨4513,71149794138⟩ 3637 pairData4513x3637=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem exclusion4513x3637 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 29097≤q) (hi : q<29425) : ExcludesPrime (4513*q) := by
  apply in_pair_band audited4513x3637 (by change Nat.Prime 4513; norm_num) prime mod (by omega)
  change q/8<3637+41
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement
