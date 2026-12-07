import SixteenQuartic38877296x65536
import SixteenQuartic38942832x65536
import SixteenQuartic39008368x65536
import SixteenQuartic39073904x65536
import SixteenQuartic39139440x65536
import SixteenQuartic39204976x65536
import SixteenQuartic39270512x65536
import SixteenQuartic39336048x65536
import SixteenBandsTo622036737
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo630425345 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<630425345) : Excludes 3274878739 p := by
  by_cases hd : p<622036737
  · exact sixteenTo622036737 pr md lo hd
  by_cases h623085313 : p<623085313
  · exact Direction.sixteenFrom38877296 pr md (by omega) h623085313
  by_cases h624133889 : p<624133889
  · exact Direction.sixteenFrom38942832 pr md (by omega) h624133889
  by_cases h625182465 : p<625182465
  · exact Direction.sixteenFrom39008368 pr md (by omega) h625182465
  by_cases h626231041 : p<626231041
  · exact Direction.sixteenFrom39073904 pr md (by omega) h626231041
  by_cases h627279617 : p<627279617
  · exact Direction.sixteenFrom39139440 pr md (by omega) h627279617
  by_cases h628328193 : p<628328193
  · exact Direction.sixteenFrom39204976 pr md (by omega) h628328193
  by_cases h629376769 : p<629376769
  · exact Direction.sixteenFrom39270512 pr md (by omega) h629376769
  exact Direction.sixteenFrom39336048 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
