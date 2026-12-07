import ComplementBand4937x618
import ComplementBand4937x1642
import ComplementBand4937x2666
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through4937to26896 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 4945≤q) (hi : q<26897) : ExcludesPrime (4937*q) := by
  by_cases l4945 : q<13137
  · exact exclusion4937x618 prime mod (by omega) l4945
  by_cases l13137 : q<21329
  · exact exclusion4937x1642 prime mod (by omega) l13137
  exact exclusion4937x2666 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
