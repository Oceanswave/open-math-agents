import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 13, 3, 3756275396395417, 5, 3, 7, 23, 3, 5, 2026305041791754, 3, 4244378051689041, 7, 3, 11, 4982241537374060, 3, 31, 5, 3, 43, 401, 3, 5, 5019926664572685, 3, 7, 717920529992554, 3, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22483 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22483 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 179865≤d) (hi : d<180121) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22483+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
