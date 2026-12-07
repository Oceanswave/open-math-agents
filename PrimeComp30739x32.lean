import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 83, 3, 5, 419, 3, 223, 1729100126105597, 3, 11, 7, 3, 10299722372212556, 5, 3, 17, 11847477120733374, 3, 5, 14233006510743178, 3, 43, 5187330556420874, 3, 7, 21811336229092, 3, 101, 5, 3, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30739 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30739 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 245913≤d) (hi : d<246169) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30739+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
