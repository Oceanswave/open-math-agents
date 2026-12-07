import SixteenQuartic35207280x65536
import SixteenQuartic35272816x65536
import SixteenQuartic35338352x65536
import SixteenQuartic35403888x65536
import SixteenQuartic35469424x65536
import SixteenQuartic35534960x65536
import SixteenQuartic35600496x65536
import SixteenQuartic35666032x65536
import SixteenBandsTo563316481
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo571705089 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<571705089) : Excludes 3274878739 p := by
  by_cases hd : p<563316481
  · exact sixteenTo563316481 pr md lo hd
  by_cases h564365057 : p<564365057
  · exact Direction.sixteenFrom35207280 pr md (by omega) h564365057
  by_cases h565413633 : p<565413633
  · exact Direction.sixteenFrom35272816 pr md (by omega) h565413633
  by_cases h566462209 : p<566462209
  · exact Direction.sixteenFrom35338352 pr md (by omega) h566462209
  by_cases h567510785 : p<567510785
  · exact Direction.sixteenFrom35403888 pr md (by omega) h567510785
  by_cases h568559361 : p<568559361
  · exact Direction.sixteenFrom35469424 pr md (by omega) h568559361
  by_cases h569607937 : p<569607937
  · exact Direction.sixteenFrom35534960 pr md (by omega) h569607937
  by_cases h570656513 : p<570656513
  · exact Direction.sixteenFrom35600496 pr md (by omega) h570656513
  exact Direction.sixteenFrom35666032 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
