import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 4727542887720810, 3, 7, 19, 3, 41, 5, 3, 7713898762079308, 7, 3, 5, 12013967313177996, 3, 9556891472484283, 17, 3, 13, 31, 3, 4700901161155249, 5, 3, 7, 7435449174658933, 3, 5, 29, 3, 151]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29395 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29395 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 235161≤d) (hi : d<235417) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29395+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
