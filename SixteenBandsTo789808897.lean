import SixteenQuartic48838768x65536
import SixteenQuartic48904304x65536
import SixteenQuartic48969840x65536
import SixteenQuartic49035376x65536
import SixteenQuartic49100912x65536
import SixteenQuartic49166448x65536
import SixteenQuartic49231984x65536
import SixteenQuartic49297520x65536
import SixteenBandsTo781420289
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo789808897 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<789808897) : Excludes 3274878739 p := by
  by_cases hd : p<781420289
  · exact sixteenTo781420289 pr md lo hd
  by_cases h782468865 : p<782468865
  · exact Direction.sixteenFrom48838768 pr md (by omega) h782468865
  by_cases h783517441 : p<783517441
  · exact Direction.sixteenFrom48904304 pr md (by omega) h783517441
  by_cases h784566017 : p<784566017
  · exact Direction.sixteenFrom48969840 pr md (by omega) h784566017
  by_cases h785614593 : p<785614593
  · exact Direction.sixteenFrom49035376 pr md (by omega) h785614593
  by_cases h786663169 : p<786663169
  · exact Direction.sixteenFrom49100912 pr md (by omega) h786663169
  by_cases h787711745 : p<787711745
  · exact Direction.sixteenFrom49166448 pr md (by omega) h787711745
  by_cases h788760321 : p<788760321
  · exact Direction.sixteenFrom49231984 pr md (by omega) h788760321
  exact Direction.sixteenFrom49297520 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
