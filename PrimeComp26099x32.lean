import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 59, 3, 7, 5, 3, 97, 457, 3, 5, 7, 3, 2800274945839562, 13, 3, 17, 401, 3, 43, 5, 3, 4408402704049674, 101, 3, 5, 7476575492173884, 3, 47, 197, 3, 11, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26099 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26099 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 208793≤d) (hi : d<209049) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26099+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
