import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 47, 7, 3, 37, 5, 3, 109, 17, 3, 5, 179, 3, 103, 23, 3, 7, 461, 3, 13, 5, 3, 3790904121057557, 7, 3, 5, 1004239594957321, 3, 107, 173, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26547 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26547 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 212377≤d) (hi : d<212633) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26547+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
