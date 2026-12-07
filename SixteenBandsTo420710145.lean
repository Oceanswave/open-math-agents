import SixteenQuartic25770096x65536
import SixteenQuartic25835632x65536
import SixteenQuartic25901168x65536
import SixteenQuartic25966704x65536
import SixteenQuartic26032240x65536
import SixteenQuartic26097776x65536
import SixteenQuartic26163312x65536
import SixteenQuartic26228848x65536
import SixteenBandsTo412321537
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo420710145 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<420710145) : Excludes 3274878739 p := by
  by_cases hd : p<412321537
  · exact sixteenTo412321537 pr md lo hd
  by_cases h413370113 : p<413370113
  · exact Direction.sixteenFrom25770096 pr md (by omega) h413370113
  by_cases h414418689 : p<414418689
  · exact Direction.sixteenFrom25835632 pr md (by omega) h414418689
  by_cases h415467265 : p<415467265
  · exact Direction.sixteenFrom25901168 pr md (by omega) h415467265
  by_cases h416515841 : p<416515841
  · exact Direction.sixteenFrom25966704 pr md (by omega) h416515841
  by_cases h417564417 : p<417564417
  · exact Direction.sixteenFrom26032240 pr md (by omega) h417564417
  by_cases h418612993 : p<418612993
  · exact Direction.sixteenFrom26097776 pr md (by omega) h418612993
  by_cases h419661569 : p<419661569
  · exact Direction.sixteenFrom26163312 pr md (by omega) h419661569
  exact Direction.sixteenFrom26228848 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
