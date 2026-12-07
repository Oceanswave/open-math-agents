import ComplementBand8929x1117
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8929to14871 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8937≤q) (hi : q<14873) : ExcludesPrime (8929*q) := by
  exact exclusion8929x1117 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
