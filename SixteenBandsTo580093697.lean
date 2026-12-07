import SixteenQuartic35731568x65536
import SixteenQuartic35797104x65536
import SixteenQuartic35862640x65536
import SixteenQuartic35928176x65536
import SixteenQuartic35993712x65536
import SixteenQuartic36059248x65536
import SixteenQuartic36124784x65536
import SixteenQuartic36190320x65536
import SixteenBandsTo571705089
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo580093697 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<580093697) : Excludes 3274878739 p := by
  by_cases hd : p<571705089
  · exact sixteenTo571705089 pr md lo hd
  by_cases h572753665 : p<572753665
  · exact Direction.sixteenFrom35731568 pr md (by omega) h572753665
  by_cases h573802241 : p<573802241
  · exact Direction.sixteenFrom35797104 pr md (by omega) h573802241
  by_cases h574850817 : p<574850817
  · exact Direction.sixteenFrom35862640 pr md (by omega) h574850817
  by_cases h575899393 : p<575899393
  · exact Direction.sixteenFrom35928176 pr md (by omega) h575899393
  by_cases h576947969 : p<576947969
  · exact Direction.sixteenFrom35993712 pr md (by omega) h576947969
  by_cases h577996545 : p<577996545
  · exact Direction.sixteenFrom36059248 pr md (by omega) h577996545
  by_cases h579045121 : p<579045121
  · exact Direction.sixteenFrom36124784 pr md (by omega) h579045121
  exact Direction.sixteenFrom36190320 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
