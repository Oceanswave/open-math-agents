import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 15364098530037640, 3, 5, 11, 3, 11093655569849363, 7, 3, 37, 19, 3, 7336296514946083, 5, 3, 11, 163, 3, 5, 157, 3, 7, 15721017539735901, 3, 17180552959603351, 20120013187399997, 3, 499, 5, 3, 191, 13, 3, 5, 17, 3, 97, 11, 3, 17085857497155738, 463, 3, 7, 5, 3, 4660103960330846, 37, 3, 5, 7, 3, 17, 41, 3, 4986267435405163, 79, 3, 13, 5, 3, 31, 179, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35090 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35090 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 280721≤d) (hi : d<281233) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35090+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
