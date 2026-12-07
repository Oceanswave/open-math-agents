import SixteenQuartic27867248x65536
import SixteenQuartic27932784x65536
import SixteenQuartic27998320x65536
import SixteenQuartic28063856x65536
import SixteenQuartic28129392x65536
import SixteenQuartic28194928x65536
import SixteenQuartic28260464x65536
import SixteenQuartic28326000x65536
import SixteenBandsTo445875969
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo454264577 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<454264577) : Excludes 3274878739 p := by
  by_cases hd : p<445875969
  · exact sixteenTo445875969 pr md lo hd
  by_cases h446924545 : p<446924545
  · exact Direction.sixteenFrom27867248 pr md (by omega) h446924545
  by_cases h447973121 : p<447973121
  · exact Direction.sixteenFrom27932784 pr md (by omega) h447973121
  by_cases h449021697 : p<449021697
  · exact Direction.sixteenFrom27998320 pr md (by omega) h449021697
  by_cases h450070273 : p<450070273
  · exact Direction.sixteenFrom28063856 pr md (by omega) h450070273
  by_cases h451118849 : p<451118849
  · exact Direction.sixteenFrom28129392 pr md (by omega) h451118849
  by_cases h452167425 : p<452167425
  · exact Direction.sixteenFrom28194928 pr md (by omega) h452167425
  by_cases h453216001 : p<453216001
  · exact Direction.sixteenFrom28260464 pr md (by omega) h453216001
  exact Direction.sixteenFrom28326000 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
