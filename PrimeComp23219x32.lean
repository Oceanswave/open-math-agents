import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2787770330787752, 431, 3, 37, 5, 3, 7, 13, 3, 5, 4331314608907768, 3, 384448015705070, 7, 3, 2179414680247989, 151, 3, 1039750744699783, 5, 3, 89, 17, 3, 5, 19, 3, 7, 11, 3, 4732611041784669, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23219 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23219 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 185753≤d) (hi : d<186009) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23219+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
