import SixteenQuartic18954352x65536
import SixteenQuartic19019888x65536
import SixteenQuartic19085424x65536
import SixteenQuartic19150960x65536
import SixteenQuartic19216496x65536
import SixteenQuartic19282032x65536
import SixteenQuartic19347568x65536
import SixteenQuartic19413104x65536
import SixteenBandsTo303269633
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo311658241 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<311658241) : Excludes 3274878739 p := by
  by_cases hd : p<303269633
  · exact sixteenTo303269633 pr md lo hd
  by_cases h304318209 : p<304318209
  · exact Direction.sixteenFrom18954352 pr md (by omega) h304318209
  by_cases h305366785 : p<305366785
  · exact Direction.sixteenFrom19019888 pr md (by omega) h305366785
  by_cases h306415361 : p<306415361
  · exact Direction.sixteenFrom19085424 pr md (by omega) h306415361
  by_cases h307463937 : p<307463937
  · exact Direction.sixteenFrom19150960 pr md (by omega) h307463937
  by_cases h308512513 : p<308512513
  · exact Direction.sixteenFrom19216496 pr md (by omega) h308512513
  by_cases h309561089 : p<309561089
  · exact Direction.sixteenFrom19282032 pr md (by omega) h309561089
  by_cases h310609665 : p<310609665
  · exact Direction.sixteenFrom19347568 pr md (by omega) h310609665
  exact Direction.sixteenFrom19413104 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
