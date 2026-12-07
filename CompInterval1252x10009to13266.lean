import ComplementBand10009x1252
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through10009to13266 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 10017≤q) (hi : q<13273) : ExcludesPrime (10009*q) := by
  exact exclusion10009x1252 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
