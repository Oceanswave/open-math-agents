import ComplementBand17x12500
import ComplementBand17x12596
import ComplementBand17x12692
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to102040 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 100001≤q) (hi : q<102041) : ExcludesPrime (17*q) := by
  by_cases l100001 : q<100769
  · exact exclusion17x12500 prime mod (by omega) l100001
  by_cases l100769 : q<101537
  · exact exclusion17x12596 prime mod (by omega) l100769
  exact exclusion17x12692 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
