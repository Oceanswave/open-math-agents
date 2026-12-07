import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 7569531187883688, 3, 3331286401957676, 17, 3, 193, 5, 3, 7, 11, 3, 5, 13, 3, 29, 7, 3, 191, 19, 3, 11, 5, 3, 59, 23, 3, 5, 241, 3, 7, 307]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31091 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31091 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 248729≤d) (hi : d<248985) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31091+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
