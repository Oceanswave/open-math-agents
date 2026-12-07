import ComplementBand521x365
import ComplementBand521x1389
import ComplementBand521x2413
import ComplementBand521x3437
import ComplementBand521x4461
import ComplementBand521x5485
import ComplementBand521x6509
import ComplementBand521x7533
import ComplementBand521x8557
import ComplementBand521x9581
import ComplementBand521x10605
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through521to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2921≤q) (hi : q<89441) : ExcludesPrime (521*q) := by
  by_cases l2921 : q<11113
  · exact exclusion521x365 prime mod (by omega) l2921
  by_cases l11113 : q<19305
  · exact exclusion521x1389 prime mod (by omega) l11113
  by_cases l19305 : q<27497
  · exact exclusion521x2413 prime mod (by omega) l19305
  by_cases l27497 : q<35689
  · exact exclusion521x3437 prime mod (by omega) l27497
  by_cases l35689 : q<43881
  · exact exclusion521x4461 prime mod (by omega) l35689
  by_cases l43881 : q<52073
  · exact exclusion521x5485 prime mod (by omega) l43881
  by_cases l52073 : q<60265
  · exact exclusion521x6509 prime mod (by omega) l52073
  by_cases l60265 : q<68457
  · exact exclusion521x7533 prime mod (by omega) l60265
  by_cases l68457 : q<76649
  · exact exclusion521x8557 prime mod (by omega) l68457
  by_cases l76649 : q<84841
  · exact exclusion521x9581 prime mod (by omega) l76649
  exact exclusion521x10605 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
