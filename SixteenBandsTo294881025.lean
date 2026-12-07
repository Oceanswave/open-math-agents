import SixteenQuartic17905776x65536
import SixteenQuartic17971312x65536
import SixteenQuartic18036848x65536
import SixteenQuartic18102384x65536
import SixteenQuartic18167920x65536
import SixteenQuartic18233456x65536
import SixteenQuartic18298992x65536
import SixteenQuartic18364528x65536
import SixteenBandsTo286492417
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo294881025 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<294881025) : Excludes 3274878739 p := by
  by_cases hd : p<286492417
  · exact sixteenTo286492417 pr md lo hd
  by_cases h287540993 : p<287540993
  · exact Direction.sixteenFrom17905776 pr md (by omega) h287540993
  by_cases h288589569 : p<288589569
  · exact Direction.sixteenFrom17971312 pr md (by omega) h288589569
  by_cases h289638145 : p<289638145
  · exact Direction.sixteenFrom18036848 pr md (by omega) h289638145
  by_cases h290686721 : p<290686721
  · exact Direction.sixteenFrom18102384 pr md (by omega) h290686721
  by_cases h291735297 : p<291735297
  · exact Direction.sixteenFrom18167920 pr md (by omega) h291735297
  by_cases h292783873 : p<292783873
  · exact Direction.sixteenFrom18233456 pr md (by omega) h292783873
  by_cases h293832449 : p<293832449
  · exact Direction.sixteenFrom18298992 pr md (by omega) h293832449
  exact Direction.sixteenFrom18364528 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
