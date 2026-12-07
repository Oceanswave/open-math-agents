import SixteenQuartic43595888x65536
import SixteenQuartic43661424x65536
import SixteenQuartic43726960x65536
import SixteenQuartic43792496x65536
import SixteenQuartic43858032x65536
import SixteenQuartic43923568x65536
import SixteenQuartic43989104x65536
import SixteenQuartic44054640x65536
import SixteenBandsTo697534209
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo705922817 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<705922817) : Excludes 3274878739 p := by
  by_cases hd : p<697534209
  · exact sixteenTo697534209 pr md lo hd
  by_cases h698582785 : p<698582785
  · exact Direction.sixteenFrom43595888 pr md (by omega) h698582785
  by_cases h699631361 : p<699631361
  · exact Direction.sixteenFrom43661424 pr md (by omega) h699631361
  by_cases h700679937 : p<700679937
  · exact Direction.sixteenFrom43726960 pr md (by omega) h700679937
  by_cases h701728513 : p<701728513
  · exact Direction.sixteenFrom43792496 pr md (by omega) h701728513
  by_cases h702777089 : p<702777089
  · exact Direction.sixteenFrom43858032 pr md (by omega) h702777089
  by_cases h703825665 : p<703825665
  · exact Direction.sixteenFrom43923568 pr md (by omega) h703825665
  by_cases h704874241 : p<704874241
  · exact Direction.sixteenFrom43989104 pr md (by omega) h704874241
  exact Direction.sixteenFrom44054640 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
