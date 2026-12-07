import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2235020077264673, 3, 7, 17, 3, 1903343380443516, 13, 3, 31, 5, 3, 4905417302606955, 11, 3, 5, 3102720257101382, 3, 649072044906435, 23, 3, 17, 19, 3, 7, 5, 3, 1253381945420415, 3376790342137155, 3, 5, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24819 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24819 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 198553≤d) (hi : d<198809) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24819+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
