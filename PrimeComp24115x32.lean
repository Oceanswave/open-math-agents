import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 29, 3, 157, 6033385505520786, 3, 2385105363549705, 5, 3, 17, 4701151640404782, 3, 5, 137, 3, 71, 548975052241644, 3, 5311060294926918, 7, 3, 19, 5, 3, 313, 151, 3, 5, 4641987867458136, 3, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24115 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24115 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 192921≤d) (hi : d<193177) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24115+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
