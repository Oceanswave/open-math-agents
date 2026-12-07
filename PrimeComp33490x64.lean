import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7029914720581607, 17, 3, 7, 16069927323281447, 3, 173, 5, 3, 283, 7, 3, 5, 19, 3, 16024677463344590, 31, 3, 13, 11, 3, 127, 5, 3, 7, 73, 3, 5, 18997469128717262, 3, 11, 7, 3, 269, 67, 3, 61, 5, 3, 313, 23, 3, 5, 59, 3, 7, 18741889251962320, 3, 157, 179, 3, 19, 5, 3, 37, 167, 3, 5, 311, 3, 139, 47, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33490 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33490 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 267921≤d) (hi : d<268433) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33490+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
