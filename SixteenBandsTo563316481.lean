import SixteenQuartic34682992x65536
import SixteenQuartic34748528x65536
import SixteenQuartic34814064x65536
import SixteenQuartic34879600x65536
import SixteenQuartic34945136x65536
import SixteenQuartic35010672x65536
import SixteenQuartic35076208x65536
import SixteenQuartic35141744x65536
import SixteenBandsTo554927873
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo563316481 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<563316481) : Excludes 3274878739 p := by
  by_cases hd : p<554927873
  · exact sixteenTo554927873 pr md lo hd
  by_cases h555976449 : p<555976449
  · exact Direction.sixteenFrom34682992 pr md (by omega) h555976449
  by_cases h557025025 : p<557025025
  · exact Direction.sixteenFrom34748528 pr md (by omega) h557025025
  by_cases h558073601 : p<558073601
  · exact Direction.sixteenFrom34814064 pr md (by omega) h558073601
  by_cases h559122177 : p<559122177
  · exact Direction.sixteenFrom34879600 pr md (by omega) h559122177
  by_cases h560170753 : p<560170753
  · exact Direction.sixteenFrom34945136 pr md (by omega) h560170753
  by_cases h561219329 : p<561219329
  · exact Direction.sixteenFrom35010672 pr md (by omega) h561219329
  by_cases h562267905 : p<562267905
  · exact Direction.sixteenFrom35076208 pr md (by omega) h562267905
  exact Direction.sixteenFrom35141744 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
