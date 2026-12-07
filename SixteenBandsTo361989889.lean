import SixteenQuartic22100080x65536
import SixteenQuartic22165616x65536
import SixteenQuartic22231152x65536
import SixteenQuartic22296688x65536
import SixteenQuartic22362224x65536
import SixteenQuartic22427760x65536
import SixteenQuartic22493296x65536
import SixteenQuartic22558832x65536
import SixteenBandsTo353601281
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo361989889 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<361989889) : Excludes 3274878739 p := by
  by_cases hd : p<353601281
  · exact sixteenTo353601281 pr md lo hd
  by_cases h354649857 : p<354649857
  · exact Direction.sixteenFrom22100080 pr md (by omega) h354649857
  by_cases h355698433 : p<355698433
  · exact Direction.sixteenFrom22165616 pr md (by omega) h355698433
  by_cases h356747009 : p<356747009
  · exact Direction.sixteenFrom22231152 pr md (by omega) h356747009
  by_cases h357795585 : p<357795585
  · exact Direction.sixteenFrom22296688 pr md (by omega) h357795585
  by_cases h358844161 : p<358844161
  · exact Direction.sixteenFrom22362224 pr md (by omega) h358844161
  by_cases h359892737 : p<359892737
  · exact Direction.sixteenFrom22427760 pr md (by omega) h359892737
  by_cases h360941313 : p<360941313
  · exact Direction.sixteenFrom22493296 pr md (by omega) h360941313
  exact Direction.sixteenFrom22558832 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
