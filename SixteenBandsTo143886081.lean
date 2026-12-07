import SixteenQuartic8468592x65536
import SixteenQuartic8534128x65536
import SixteenQuartic8599664x65536
import SixteenQuartic8665200x65536
import SixteenQuartic8730736x65536
import SixteenQuartic8796272x65536
import SixteenQuartic8861808x65536
import SixteenQuartic8927344x65536
import SixteenBandsTo135497473
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo143886081 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<143886081) : Excludes 3274878739 p := by
  by_cases hd : p<135497473
  · exact sixteenTo135497473 pr md lo hd
  by_cases h136546049 : p<136546049
  · exact Direction.sixteenFrom8468592 pr md (by omega) h136546049
  by_cases h137594625 : p<137594625
  · exact Direction.sixteenFrom8534128 pr md (by omega) h137594625
  by_cases h138643201 : p<138643201
  · exact Direction.sixteenFrom8599664 pr md (by omega) h138643201
  by_cases h139691777 : p<139691777
  · exact Direction.sixteenFrom8665200 pr md (by omega) h139691777
  by_cases h140740353 : p<140740353
  · exact Direction.sixteenFrom8730736 pr md (by omega) h140740353
  by_cases h141788929 : p<141788929
  · exact Direction.sixteenFrom8796272 pr md (by omega) h141788929
  by_cases h142837505 : p<142837505
  · exact Direction.sixteenFrom8861808 pr md (by omega) h142837505
  exact Direction.sixteenFrom8927344 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
