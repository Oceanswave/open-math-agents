import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [499, 3, 103, 5, 3, 19, 15144437868204777, 3, 5, 521, 3, 79, 31, 3, 193, 7, 3, 41, 5, 3, 43, 13, 3, 5, 19, 3, 11, 23, 3, 7, 9753325898331398, 3, 14251512658104182, 5, 3, 101, 7, 3, 5, 10759057645421796, 3, 37, 373, 3, 109, 22050021600850030, 3, 13, 5, 3, 7, 25348110812286753, 3, 5, 8541318745740840, 3, 181, 7, 3, 11, 13, 3, 19, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38610 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38610 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 308881≤d) (hi : d<309393) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38610+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
