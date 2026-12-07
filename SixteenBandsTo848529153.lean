import SixteenQuartic52508784x65536
import SixteenQuartic52574320x65536
import SixteenQuartic52639856x65536
import SixteenQuartic52705392x65536
import SixteenQuartic52770928x65536
import SixteenQuartic52836464x65536
import SixteenQuartic52902000x65536
import SixteenQuartic52967536x65536
import SixteenBandsTo840140545
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo848529153 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<848529153) : Excludes 3274878739 p := by
  by_cases hd : p<840140545
  · exact sixteenTo840140545 pr md lo hd
  by_cases h841189121 : p<841189121
  · exact Direction.sixteenFrom52508784 pr md (by omega) h841189121
  by_cases h842237697 : p<842237697
  · exact Direction.sixteenFrom52574320 pr md (by omega) h842237697
  by_cases h843286273 : p<843286273
  · exact Direction.sixteenFrom52639856 pr md (by omega) h843286273
  by_cases h844334849 : p<844334849
  · exact Direction.sixteenFrom52705392 pr md (by omega) h844334849
  by_cases h845383425 : p<845383425
  · exact Direction.sixteenFrom52770928 pr md (by omega) h845383425
  by_cases h846432001 : p<846432001
  · exact Direction.sixteenFrom52836464 pr md (by omega) h846432001
  by_cases h847480577 : p<847480577
  · exact Direction.sixteenFrom52902000 pr md (by omega) h847480577
  exact Direction.sixteenFrom52967536 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
