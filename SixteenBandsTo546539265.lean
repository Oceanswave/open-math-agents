import SixteenQuartic33634416x65536
import SixteenQuartic33699952x65536
import SixteenQuartic33765488x65536
import SixteenQuartic33831024x65536
import SixteenQuartic33896560x65536
import SixteenQuartic33962096x65536
import SixteenQuartic34027632x65536
import SixteenQuartic34093168x65536
import SixteenBandsTo538150657
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo546539265 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<546539265) : Excludes 3274878739 p := by
  by_cases hd : p<538150657
  · exact sixteenTo538150657 pr md lo hd
  by_cases h539199233 : p<539199233
  · exact Direction.sixteenFrom33634416 pr md (by omega) h539199233
  by_cases h540247809 : p<540247809
  · exact Direction.sixteenFrom33699952 pr md (by omega) h540247809
  by_cases h541296385 : p<541296385
  · exact Direction.sixteenFrom33765488 pr md (by omega) h541296385
  by_cases h542344961 : p<542344961
  · exact Direction.sixteenFrom33831024 pr md (by omega) h542344961
  by_cases h543393537 : p<543393537
  · exact Direction.sixteenFrom33896560 pr md (by omega) h543393537
  by_cases h544442113 : p<544442113
  · exact Direction.sixteenFrom33962096 pr md (by omega) h544442113
  by_cases h545490689 : p<545490689
  · exact Direction.sixteenFrom34027632 pr md (by omega) h545490689
  exact Direction.sixteenFrom34093168 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
