import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 59, 3, 463, 7, 3, 89, 13, 3, 1653284539148533, 5, 3, 8045902265322090, 11, 3, 5, 151, 3, 7, 43, 3, 467, 53, 3, 11, 5, 3, 61, 31, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29107 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29107 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 232857≤d) (hi : d<233113) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29107+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
