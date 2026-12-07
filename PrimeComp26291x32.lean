import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 29, 3, 11, 6303330368427621, 3, 79, 5, 3, 5126785728728308, 17, 3, 5, 163, 3, 389, 13, 3, 23, 369381698357805, 3, 7, 5, 3, 31, 11, 3, 5, 7, 3, 29, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26291 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26291 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 210329≤d) (hi : d<210585) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26291+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
