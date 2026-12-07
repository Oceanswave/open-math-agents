import ComplementBand241x789
import ComplementBand241x1813
import ComplementBand241x2837
import ComplementBand241x3861
import ComplementBand241x4885
import ComplementBand241x5909
import ComplementBand241x6933
import ComplementBand241x7957
import ComplementBand241x8981
import ComplementBand241x10005
import ComplementBand241x11029
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through241to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 6313≤q) (hi : q<89441) : ExcludesPrime (241*q) := by
  by_cases l6313 : q<14505
  · exact exclusion241x789 prime mod (by omega) l6313
  by_cases l14505 : q<22697
  · exact exclusion241x1813 prime mod (by omega) l14505
  by_cases l22697 : q<30889
  · exact exclusion241x2837 prime mod (by omega) l22697
  by_cases l30889 : q<39081
  · exact exclusion241x3861 prime mod (by omega) l30889
  by_cases l39081 : q<47273
  · exact exclusion241x4885 prime mod (by omega) l39081
  by_cases l47273 : q<55465
  · exact exclusion241x5909 prime mod (by omega) l47273
  by_cases l55465 : q<63657
  · exact exclusion241x6933 prime mod (by omega) l55465
  by_cases l63657 : q<71849
  · exact exclusion241x7957 prime mod (by omega) l63657
  by_cases l71849 : q<80041
  · exact exclusion241x8981 prime mod (by omega) l71849
  by_cases l80041 : q<88233
  · exact exclusion241x10005 prime mod (by omega) l80041
  exact exclusion241x11029 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
