import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 157, 7, 3, 5, 67, 3, 97, 4131527446718467, 3, 7744739642886196, 13, 3, 421, 5, 3, 7, 1436826922572309, 3, 5, 11, 3, 127, 7, 3, 19, 379, 3, 17, 5, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29299 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29299 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 234393≤d) (hi : d<234649) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29299+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
