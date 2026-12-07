import SixteenQuartic31012976x65536
import SixteenQuartic31078512x65536
import SixteenQuartic31144048x65536
import SixteenQuartic31209584x65536
import SixteenQuartic31275120x65536
import SixteenQuartic31340656x65536
import SixteenQuartic31406192x65536
import SixteenQuartic31471728x65536
import SixteenBandsTo496207617
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo504596225 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<504596225) : Excludes 3274878739 p := by
  by_cases hd : p<496207617
  · exact sixteenTo496207617 pr md lo hd
  by_cases h497256193 : p<497256193
  · exact Direction.sixteenFrom31012976 pr md (by omega) h497256193
  by_cases h498304769 : p<498304769
  · exact Direction.sixteenFrom31078512 pr md (by omega) h498304769
  by_cases h499353345 : p<499353345
  · exact Direction.sixteenFrom31144048 pr md (by omega) h499353345
  by_cases h500401921 : p<500401921
  · exact Direction.sixteenFrom31209584 pr md (by omega) h500401921
  by_cases h501450497 : p<501450497
  · exact Direction.sixteenFrom31275120 pr md (by omega) h501450497
  by_cases h502499073 : p<502499073
  · exact Direction.sixteenFrom31340656 pr md (by omega) h502499073
  by_cases h503547649 : p<503547649
  · exact Direction.sixteenFrom31406192 pr md (by omega) h503547649
  exact Direction.sixteenFrom31471728 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
