import SixteenQuartic46741616x65536
import SixteenQuartic46807152x65536
import SixteenQuartic46872688x65536
import SixteenQuartic46938224x65536
import SixteenQuartic47003760x65536
import SixteenQuartic47069296x65536
import SixteenQuartic47134832x65536
import SixteenQuartic47200368x65536
import SixteenBandsTo747865857
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo756254465 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<756254465) : Excludes 3274878739 p := by
  by_cases hd : p<747865857
  · exact sixteenTo747865857 pr md lo hd
  by_cases h748914433 : p<748914433
  · exact Direction.sixteenFrom46741616 pr md (by omega) h748914433
  by_cases h749963009 : p<749963009
  · exact Direction.sixteenFrom46807152 pr md (by omega) h749963009
  by_cases h751011585 : p<751011585
  · exact Direction.sixteenFrom46872688 pr md (by omega) h751011585
  by_cases h752060161 : p<752060161
  · exact Direction.sixteenFrom46938224 pr md (by omega) h752060161
  by_cases h753108737 : p<753108737
  · exact Direction.sixteenFrom47003760 pr md (by omega) h753108737
  by_cases h754157313 : p<754157313
  · exact Direction.sixteenFrom47069296 pr md (by omega) h754157313
  by_cases h755205889 : p<755205889
  · exact Direction.sixteenFrom47134832 pr md (by omega) h755205889
  exact Direction.sixteenFrom47200368 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
