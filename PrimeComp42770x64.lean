import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [577, 67, 3, 5, 17, 3, 7, 23, 3, 19220950688059683, 34604397033560442, 3, 15762983028885723, 5, 3, 19638479694178967, 101, 3, 5, 97, 3, 13, 4526719246545586, 3, 11, 19, 3, 7, 5, 3, 23, 43, 3, 5, 7, 3, 19095027038297124, 31, 3, 41, 14325080169345688, 3, 25894746093409149, 5, 3, 35209749477595331, 11, 3, 5, 7217478170040411, 3, 19316030120235445, 29, 3, 38459370214743125, 7, 3, 11, 5, 3, 13, 277, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42770 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42770 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 342161≤d) (hi : d<342673) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42770+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
