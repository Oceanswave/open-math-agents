import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [241, 1171349741338266, 3, 227, 109, 3, 23, 5, 3, 7, 4970144754627212, 3, 5, 19, 3, 1142752862271691, 7, 3, 59, 3138125837977779, 3, 6047751161084196, 5, 3, 7216366513869852, 13, 3, 5, 7371477567847396, 3, 7, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24371 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24371 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 194969≤d) (hi : d<195225) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24371+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
