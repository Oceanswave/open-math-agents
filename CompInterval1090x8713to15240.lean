import ComplementBand8713x1090
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8713to15240 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8721≤q) (hi : q<15241) : ExcludesPrime (8713*q) := by
  exact exclusion8713x1090 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
