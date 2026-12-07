import SixteenQuartic25245808x65536
import SixteenQuartic25311344x65536
import SixteenQuartic25376880x65536
import SixteenQuartic25442416x65536
import SixteenQuartic25507952x65536
import SixteenQuartic25573488x65536
import SixteenQuartic25639024x65536
import SixteenQuartic25704560x65536
import SixteenBandsTo403932929
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo412321537 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<412321537) : Excludes 3274878739 p := by
  by_cases hd : p<403932929
  · exact sixteenTo403932929 pr md lo hd
  by_cases h404981505 : p<404981505
  · exact Direction.sixteenFrom25245808 pr md (by omega) h404981505
  by_cases h406030081 : p<406030081
  · exact Direction.sixteenFrom25311344 pr md (by omega) h406030081
  by_cases h407078657 : p<407078657
  · exact Direction.sixteenFrom25376880 pr md (by omega) h407078657
  by_cases h408127233 : p<408127233
  · exact Direction.sixteenFrom25442416 pr md (by omega) h408127233
  by_cases h409175809 : p<409175809
  · exact Direction.sixteenFrom25507952 pr md (by omega) h409175809
  by_cases h410224385 : p<410224385
  · exact Direction.sixteenFrom25573488 pr md (by omega) h410224385
  by_cases h411272961 : p<411272961
  · exact Direction.sixteenFrom25639024 pr md (by omega) h411272961
  exact Direction.sixteenFrom25704560 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
