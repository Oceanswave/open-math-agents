import SixteenQuartic5847152x65536
import SixteenQuartic5912688x65536
import SixteenQuartic5978224x65536
import SixteenQuartic6043760x65536
import SixteenQuartic6109296x65536
import SixteenQuartic6174832x65536
import SixteenQuartic6240368x65536
import SixteenQuartic6305904x65536
import SixteenBandsTo93554433
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo101943041 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<101943041) : Excludes 3274878739 p := by
  by_cases hd : p<93554433
  · exact sixteenTo93554433 pr md lo hd
  by_cases h94603009 : p<94603009
  · exact Direction.sixteenFrom5847152 pr md (by omega) h94603009
  by_cases h95651585 : p<95651585
  · exact Direction.sixteenFrom5912688 pr md (by omega) h95651585
  by_cases h96700161 : p<96700161
  · exact Direction.sixteenFrom5978224 pr md (by omega) h96700161
  by_cases h97748737 : p<97748737
  · exact Direction.sixteenFrom6043760 pr md (by omega) h97748737
  by_cases h98797313 : p<98797313
  · exact Direction.sixteenFrom6109296 pr md (by omega) h98797313
  by_cases h99845889 : p<99845889
  · exact Direction.sixteenFrom6174832 pr md (by omega) h99845889
  by_cases h100894465 : p<100894465
  · exact Direction.sixteenFrom6240368 pr md (by omega) h100894465
  exact Direction.sixteenFrom6305904 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
