import SixteenQuartic49363056x65536
import SixteenQuartic49428592x65536
import SixteenQuartic49494128x65536
import SixteenQuartic49559664x65536
import SixteenQuartic49625200x65536
import SixteenQuartic49690736x65536
import SixteenQuartic49756272x65536
import SixteenQuartic49821808x65536
import SixteenBandsTo789808897
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo798197505 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<798197505) : Excludes 3274878739 p := by
  by_cases hd : p<789808897
  · exact sixteenTo789808897 pr md lo hd
  by_cases h790857473 : p<790857473
  · exact Direction.sixteenFrom49363056 pr md (by omega) h790857473
  by_cases h791906049 : p<791906049
  · exact Direction.sixteenFrom49428592 pr md (by omega) h791906049
  by_cases h792954625 : p<792954625
  · exact Direction.sixteenFrom49494128 pr md (by omega) h792954625
  by_cases h794003201 : p<794003201
  · exact Direction.sixteenFrom49559664 pr md (by omega) h794003201
  by_cases h795051777 : p<795051777
  · exact Direction.sixteenFrom49625200 pr md (by omega) h795051777
  by_cases h796100353 : p<796100353
  · exact Direction.sixteenFrom49690736 pr md (by omega) h796100353
  by_cases h797148929 : p<797148929
  · exact Direction.sixteenFrom49756272 pr md (by omega) h797148929
  exact Direction.sixteenFrom49821808 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
