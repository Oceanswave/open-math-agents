import ComplementBand6217x778
import ComplementBand6217x1802
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6217to21358 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6225≤q) (hi : q<21361) : ExcludesPrime (6217*q) := by
  by_cases l6225 : q<14417
  · exact exclusion6217x778 prime mod (by omega) l6225
  exact exclusion6217x1802 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
