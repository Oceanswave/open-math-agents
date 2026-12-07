import SixteenQuartic40974448x65536
import SixteenQuartic41039984x65536
import SixteenQuartic41105520x65536
import SixteenQuartic41171056x65536
import SixteenQuartic41236592x65536
import SixteenQuartic41302128x65536
import SixteenQuartic41367664x65536
import SixteenQuartic41433200x65536
import SixteenBandsTo655591169
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo663979777 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<663979777) : Excludes 3274878739 p := by
  by_cases hd : p<655591169
  · exact sixteenTo655591169 pr md lo hd
  by_cases h656639745 : p<656639745
  · exact Direction.sixteenFrom40974448 pr md (by omega) h656639745
  by_cases h657688321 : p<657688321
  · exact Direction.sixteenFrom41039984 pr md (by omega) h657688321
  by_cases h658736897 : p<658736897
  · exact Direction.sixteenFrom41105520 pr md (by omega) h658736897
  by_cases h659785473 : p<659785473
  · exact Direction.sixteenFrom41171056 pr md (by omega) h659785473
  by_cases h660834049 : p<660834049
  · exact Direction.sixteenFrom41236592 pr md (by omega) h660834049
  by_cases h661882625 : p<661882625
  · exact Direction.sixteenFrom41302128 pr md (by omega) h661882625
  by_cases h662931201 : p<662931201
  · exact Direction.sixteenFrom41367664 pr md (by omega) h662931201
  exact Direction.sixteenFrom41433200 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
