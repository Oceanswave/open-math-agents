import SixteenQuartic47265904x65536
import SixteenQuartic47331440x65536
import SixteenQuartic47396976x65536
import SixteenQuartic47462512x65536
import SixteenQuartic47528048x65536
import SixteenQuartic47593584x65536
import SixteenQuartic47659120x65536
import SixteenQuartic47724656x65536
import SixteenBandsTo756254465
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo764643073 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<764643073) : Excludes 3274878739 p := by
  by_cases hd : p<756254465
  · exact sixteenTo756254465 pr md lo hd
  by_cases h757303041 : p<757303041
  · exact Direction.sixteenFrom47265904 pr md (by omega) h757303041
  by_cases h758351617 : p<758351617
  · exact Direction.sixteenFrom47331440 pr md (by omega) h758351617
  by_cases h759400193 : p<759400193
  · exact Direction.sixteenFrom47396976 pr md (by omega) h759400193
  by_cases h760448769 : p<760448769
  · exact Direction.sixteenFrom47462512 pr md (by omega) h760448769
  by_cases h761497345 : p<761497345
  · exact Direction.sixteenFrom47528048 pr md (by omega) h761497345
  by_cases h762545921 : p<762545921
  · exact Direction.sixteenFrom47593584 pr md (by omega) h762545921
  by_cases h763594497 : p<763594497
  · exact Direction.sixteenFrom47659120 pr md (by omega) h763594497
  exact Direction.sixteenFrom47724656 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
