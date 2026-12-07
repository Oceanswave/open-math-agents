import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [367, 3, 101, 31, 3, 61, 5, 3, 43, 11, 3, 5, 13, 3, 443, 223, 3, 139, 7, 3, 11, 5, 3, 17, 53, 3, 5, 193, 3, 3216310244573086, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28947 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28947 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 231577≤d) (hi : d<231833) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28947+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
