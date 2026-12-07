import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 5, 3, 3378945656302391, 13, 3, 5, 6679451321792327, 3, 17, 2136565951043597, 3, 29, 7, 3, 73, 5, 3, 8950030342088312, 11, 3, 5, 53, 3, 31, 89, 3, 7, 3687920633935745, 3, 11, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29267 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29267 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 234137≤d) (hi : d<234393) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29267+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
