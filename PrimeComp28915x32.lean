import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 73, 3, 17, 13, 3, 401, 5, 3, 19, 9749932857705721, 3, 5, 899061285153139, 3, 23, 59, 3, 11, 11820540088748971, 3, 7, 5, 3, 127, 7138376758296256, 3, 5, 7, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28915 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28915 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 231321≤d) (hi : d<231577) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28915+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
