import ComplementBand41x56652
import ComplementBand41x57676
import ComplementBand41x58700
import ComplementBand41x59724
import ComplementBand41x60748
import ComplementBand41x61772
import ComplementBand41x62796
import ComplementBand41x63820
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to518752 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 453217≤q) (hi : q<518753) : ExcludesPrime (41*q) := by
  by_cases l453217 : q<461409
  · exact exclusion41x56652 prime mod (by omega) l453217
  by_cases l461409 : q<469601
  · exact exclusion41x57676 prime mod (by omega) l461409
  by_cases l469601 : q<477793
  · exact exclusion41x58700 prime mod (by omega) l469601
  by_cases l477793 : q<485985
  · exact exclusion41x59724 prime mod (by omega) l477793
  by_cases l485985 : q<494177
  · exact exclusion41x60748 prime mod (by omega) l485985
  by_cases l494177 : q<502369
  · exact exclusion41x61772 prime mod (by omega) l494177
  by_cases l502369 : q<510561
  · exact exclusion41x62796 prime mod (by omega) l502369
  exact exclusion41x63820 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
