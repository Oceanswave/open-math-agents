import ComplementBand6481x811
import ComplementBand6481x1835
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through6481to20488 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6489≤q) (hi : q<20489) : ExcludesPrime (6481*q) := by
  by_cases l6489 : q<14681
  · exact exclusion6481x811 prime mod (by omega) l6489
  exact exclusion6481x1835 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
