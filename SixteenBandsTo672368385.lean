import SixteenQuartic41498736x65536
import SixteenQuartic41564272x65536
import SixteenQuartic41629808x65536
import SixteenQuartic41695344x65536
import SixteenQuartic41760880x65536
import SixteenQuartic41826416x65536
import SixteenQuartic41891952x65536
import SixteenQuartic41957488x65536
import SixteenBandsTo663979777
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo672368385 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<672368385) : Excludes 3274878739 p := by
  by_cases hd : p<663979777
  · exact sixteenTo663979777 pr md lo hd
  by_cases h665028353 : p<665028353
  · exact Direction.sixteenFrom41498736 pr md (by omega) h665028353
  by_cases h666076929 : p<666076929
  · exact Direction.sixteenFrom41564272 pr md (by omega) h666076929
  by_cases h667125505 : p<667125505
  · exact Direction.sixteenFrom41629808 pr md (by omega) h667125505
  by_cases h668174081 : p<668174081
  · exact Direction.sixteenFrom41695344 pr md (by omega) h668174081
  by_cases h669222657 : p<669222657
  · exact Direction.sixteenFrom41760880 pr md (by omega) h669222657
  by_cases h670271233 : p<670271233
  · exact Direction.sixteenFrom41826416 pr md (by omega) h670271233
  by_cases h671319809 : p<671319809
  · exact Direction.sixteenFrom41891952 pr md (by omega) h671319809
  exact Direction.sixteenFrom41957488 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
