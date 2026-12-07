import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 61, 11587768685881547, 3, 67, 5, 3, 1590751968931472, 467, 3, 5, 11, 3, 7, 10977940326377744, 3, 17, 8179603565447559, 3, 443, 5, 3, 11, 41, 3, 5, 71, 3, 103, 43, 3, 13, 23, 3, 7, 5, 3, 4066964739269267, 29, 3, 5, 7, 3, 59, 11, 3, 47, 4912193566367005, 3, 3752967781679586, 5, 3, 83, 16180390083261244, 3, 5, 223, 3, 17327311386418356, 281, 3, 73, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34258 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34258 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 274065≤d) (hi : d<274577) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34258+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
