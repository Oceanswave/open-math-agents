import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 29, 17, 3, 5, 7, 3, 19, 22981589805226308, 3, 73, 1643265801972879, 3, 13, 5, 3, 293, 61, 3, 5, 463, 3, 23, 157, 3, 11, 7, 3, 107, 5, 3, 6496099177205572, 1079879524924143, 3, 5, 331, 3, 41, 239, 3, 7, 67, 3, 37, 5, 3, 31, 7, 3, 5, 11680357326256385, 3, 13, 17, 3, 229, 11003378348339718, 3, 11, 5, 3, 7, 15166146084357925]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36498 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36498 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 291985≤d) (hi : d<292497) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36498+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
