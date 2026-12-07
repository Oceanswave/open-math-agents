import SixteenQuartic16857200x65536
import SixteenQuartic16922736x65536
import SixteenQuartic16988272x65536
import SixteenQuartic17053808x65536
import SixteenQuartic17119344x65536
import SixteenQuartic17184880x65536
import SixteenQuartic17250416x65536
import SixteenQuartic17315952x65536
import SixteenBandsTo269715201
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo278103809 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<278103809) : Excludes 3274878739 p := by
  by_cases hd : p<269715201
  · exact sixteenTo269715201 pr md lo hd
  by_cases h270763777 : p<270763777
  · exact Direction.sixteenFrom16857200 pr md (by omega) h270763777
  by_cases h271812353 : p<271812353
  · exact Direction.sixteenFrom16922736 pr md (by omega) h271812353
  by_cases h272860929 : p<272860929
  · exact Direction.sixteenFrom16988272 pr md (by omega) h272860929
  by_cases h273909505 : p<273909505
  · exact Direction.sixteenFrom17053808 pr md (by omega) h273909505
  by_cases h274958081 : p<274958081
  · exact Direction.sixteenFrom17119344 pr md (by omega) h274958081
  by_cases h276006657 : p<276006657
  · exact Direction.sixteenFrom17184880 pr md (by omega) h276006657
  by_cases h277055233 : p<277055233
  · exact Direction.sixteenFrom17250416 pr md (by omega) h277055233
  exact Direction.sixteenFrom17315952 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
