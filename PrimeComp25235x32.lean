import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6669461670144072, 1590067199048225, 3, 5, 19, 3, 7, 5954676792122485, 3, 4116787182227915, 2334785576949149, 3, 17, 5, 3, 5763963044411524, 23, 3, 5, 13, 3, 1217850399047255, 37, 3, 397, 11, 3, 7, 5, 3, 4994542085287157, 3214947844891259]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25235 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25235 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 201881≤d) (hi : d<202137) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25235+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
