import ComplementBand8273x1035
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8273to16050 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8281≤q) (hi : q<16057) : ExcludesPrime (8273*q) := by
  exact exclusion8273x1035 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
