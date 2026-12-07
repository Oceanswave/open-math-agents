import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13095028161056487, 3, 13, 17, 3, 59, 798452360303853, 3, 7, 5, 3, 16843737600803913, 11, 3, 5, 7, 3, 6361369412399874, 29, 3, 17, 23, 3, 11, 5, 3, 5109418836888464, 9626700769726726, 3, 5, 53, 3, 15218691061309665, 13713329577556623, 3, 1312694441599135, 7, 3, 5584823262875156, 5, 3, 13, 19, 3, 5, 11, 3, 29, 449, 3, 7, 9399657486918645, 3, 6528052248427310, 5, 3, 11, 7, 3, 5, 14017499509240582, 3, 8268973887898951, 41]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33234 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33234 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 265873≤d) (hi : d<266385) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33234+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
