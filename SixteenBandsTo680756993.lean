import SixteenQuartic42023024x65536
import SixteenQuartic42088560x65536
import SixteenQuartic42154096x65536
import SixteenQuartic42219632x65536
import SixteenQuartic42285168x65536
import SixteenQuartic42350704x65536
import SixteenQuartic42416240x65536
import SixteenQuartic42481776x65536
import SixteenBandsTo672368385
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo680756993 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<680756993) : Excludes 3274878739 p := by
  by_cases hd : p<672368385
  · exact sixteenTo672368385 pr md lo hd
  by_cases h673416961 : p<673416961
  · exact Direction.sixteenFrom42023024 pr md (by omega) h673416961
  by_cases h674465537 : p<674465537
  · exact Direction.sixteenFrom42088560 pr md (by omega) h674465537
  by_cases h675514113 : p<675514113
  · exact Direction.sixteenFrom42154096 pr md (by omega) h675514113
  by_cases h676562689 : p<676562689
  · exact Direction.sixteenFrom42219632 pr md (by omega) h676562689
  by_cases h677611265 : p<677611265
  · exact Direction.sixteenFrom42285168 pr md (by omega) h677611265
  by_cases h678659841 : p<678659841
  · exact Direction.sixteenFrom42350704 pr md (by omega) h678659841
  by_cases h679708417 : p<679708417
  · exact Direction.sixteenFrom42416240 pr md (by omega) h679708417
  exact Direction.sixteenFrom42481776 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
