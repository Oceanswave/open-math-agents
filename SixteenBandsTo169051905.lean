import SixteenQuartic10041456x65536
import SixteenQuartic10106992x65536
import SixteenQuartic10172528x65536
import SixteenQuartic10238064x65536
import SixteenQuartic10303600x65536
import SixteenQuartic10369136x65536
import SixteenQuartic10434672x65536
import SixteenQuartic10500208x65536
import SixteenBandsTo160663297
namespace PowerfulEuclid.PrimeFactorBound
theorem sixteenTo169051905 {p : ℕ} (pr : p.Prime) (md : p%16=1) (lo : 60000001≤p) (hi : p<169051905) : Excludes 3274878739 p := by
  by_cases hd : p<160663297
  · exact sixteenTo160663297 pr md lo hd
  by_cases h161711873 : p<161711873
  · exact Direction.sixteenFrom10041456 pr md (by omega) h161711873
  by_cases h162760449 : p<162760449
  · exact Direction.sixteenFrom10106992 pr md (by omega) h162760449
  by_cases h163809025 : p<163809025
  · exact Direction.sixteenFrom10172528 pr md (by omega) h163809025
  by_cases h164857601 : p<164857601
  · exact Direction.sixteenFrom10238064 pr md (by omega) h164857601
  by_cases h165906177 : p<165906177
  · exact Direction.sixteenFrom10303600 pr md (by omega) h165906177
  by_cases h166954753 : p<166954753
  · exact Direction.sixteenFrom10369136 pr md (by omega) h166954753
  by_cases h168003329 : p<168003329
  · exact Direction.sixteenFrom10434672 pr md (by omega) h168003329
  exact Direction.sixteenFrom10500208 pr md (by omega) hi
end PowerfulEuclid.PrimeFactorBound
