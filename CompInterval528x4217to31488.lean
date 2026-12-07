import ComplementBand4217x528
import ComplementBand4217x1552
import ComplementBand4217x2576
import ComplementBand4217x3600
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4217to31488 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4225≤q) (hi : q<31489) : ExcludesPrime (4217*q) := by
  by_cases l4225 : q<12417
  · exact exclusion4217x528 prime mod (by omega) l4225
  by_cases l12417 : q<20609
  · exact exclusion4217x1552 prime mod (by omega) l12417
  by_cases l20609 : q<28801
  · exact exclusion4217x2576 prime mod (by omega) l20609
  exact exclusion4217x3600 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
