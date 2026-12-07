import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 11, 3, 17, 7, 3, 13, 4352774037483366, 3, 233, 5, 3, 11, 3090150928508131, 3, 5, 419331440295327, 3, 7, 13, 3, 31, 3758917136374217, 3, 193, 5, 3, 1203353651192879, 389, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22387 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22387 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 179097≤d) (hi : d<179353) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22387+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
