import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 239, 3, 13, 2677329281650542, 3, 11, 5, 3, 349, 59, 3, 5, 127, 3, 137, 13, 3, 71, 23, 3, 7, 5, 3, 717642060523906, 17, 3, 5, 7, 3, 269]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22195 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22195 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 177561≤d) (hi : d<177817) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22195+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
