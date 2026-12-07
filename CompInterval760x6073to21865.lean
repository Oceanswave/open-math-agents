import ComplementBand6073x760
import ComplementBand6073x1784
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6073to21865 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6081≤q) (hi : q<21873) : ExcludesPrime (6073*q) := by
  by_cases l6081 : q<14273
  · exact exclusion6073x760 prime mod (by omega) l6081
  exact exclusion6073x1784 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
