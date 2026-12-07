import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 41, 499, 3, 8136621493972627, 5, 3, 13, 271, 3, 5, 11, 3, 15079360599059305, 8155102604390030, 3, 23, 37, 3, 7, 5, 3, 11, 17, 3, 5, 7, 3, 31, 3451558777042896, 3, 5363603390712606]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31123 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31123 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 248985≤d) (hi : d<249241) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31123+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
