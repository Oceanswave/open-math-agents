import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 23, 4178169871438270, 3, 5, 19, 3, 901531657693541, 5305128493980295, 3, 83, 79, 3, 7, 5, 3, 1179333981102426, 29, 3, 5, 7, 3, 13, 4000100823063594, 3, 379, 11, 3, 229, 5, 3, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22099 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22099 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 176793≤d) (hi : d<177049) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22099+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
