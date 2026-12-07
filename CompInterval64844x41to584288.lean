import ComplementBand41x64844
import ComplementBand41x65868
import ComplementBand41x66892
import ComplementBand41x67916
import ComplementBand41x68940
import ComplementBand41x69964
import ComplementBand41x70988
import ComplementBand41x72012
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to584288 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 518753≤q) (hi : q<584289) : ExcludesPrime (41*q) := by
  by_cases l518753 : q<526945
  · exact exclusion41x64844 prime mod (by omega) l518753
  by_cases l526945 : q<535137
  · exact exclusion41x65868 prime mod (by omega) l526945
  by_cases l535137 : q<543329
  · exact exclusion41x66892 prime mod (by omega) l535137
  by_cases l543329 : q<551521
  · exact exclusion41x67916 prime mod (by omega) l543329
  by_cases l551521 : q<559713
  · exact exclusion41x68940 prime mod (by omega) l551521
  by_cases l559713 : q<567905
  · exact exclusion41x69964 prime mod (by omega) l559713
  by_cases l567905 : q<576097
  · exact exclusion41x70988 prime mod (by omega) l567905
  exact exclusion41x72012 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
