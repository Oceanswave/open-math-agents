import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 179, 13, 3, 5, 7, 3, 1961823525843031, 17, 3, 73, 71400042339811184, 3, 587, 5, 3, 25175663130477052, 67840148523645806, 3, 5, 11, 3, 31, 85587023825555976, 3, 17, 7, 3, 13, 5, 3, 11, 29, 3, 5, 99510006067641831, 3, 58648950239320328, 107, 3, 7, 13, 3, 41, 5, 3, 373, 7, 3, 5, 23, 3, 11933635721762031, 11, 3, 359, 16588635281172850, 3, 53, 5, 3, 7, 37, 3, 5, 227, 3, 13, 7, 3, 1365058853562304, 113, 3, 23, 5, 3, 17, 43, 3, 5, 13, 3, 7, 73, 3, 34044678142417173, 11, 3, 109, 5, 3, 64193598388094824, 271, 3, 5, 54557950234607779, 3, 11, 4793905606366150, 3, 70142676658820866, 491, 3, 7, 5, 3, 13, 157, 3, 5, 7, 3, 55538038525987872, 281, 3, 31, 19, 3, 59, 5, 3, 72552993162022923, 55588138701366791, 3, 5, 41, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59494 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59494 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 475953≤d) (hi : d<476977) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59494+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
