import SixteenQuartic31537264x65536
import SixteenQuartic31602800x65536
import SixteenQuartic31668336x65536
import SixteenQuartic31733872x65536
import SixteenQuartic31799408x65536
import SixteenQuartic31864944x65536
import SixteenQuartic31930480x65536
import SixteenQuartic31996016x65536
import SixteenBandsTo504596225
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo512984833 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<512984833) : Excludes 3274878739 p := by
  by_cases hd : p<504596225
  · exact sixteenTo504596225 pr md lo hd
  by_cases h505644801 : p<505644801
  · exact Direction.sixteenFrom31537264 pr md (by omega) h505644801
  by_cases h506693377 : p<506693377
  · exact Direction.sixteenFrom31602800 pr md (by omega) h506693377
  by_cases h507741953 : p<507741953
  · exact Direction.sixteenFrom31668336 pr md (by omega) h507741953
  by_cases h508790529 : p<508790529
  · exact Direction.sixteenFrom31733872 pr md (by omega) h508790529
  by_cases h509839105 : p<509839105
  · exact Direction.sixteenFrom31799408 pr md (by omega) h509839105
  by_cases h510887681 : p<510887681
  · exact Direction.sixteenFrom31864944 pr md (by omega) h510887681
  by_cases h511936257 : p<511936257
  · exact Direction.sixteenFrom31930480 pr md (by omega) h511936257
  exact Direction.sixteenFrom31996016 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
