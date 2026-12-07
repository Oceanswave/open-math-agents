import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 11, 3, 5, 41, 3, 397, 7, 3, 17, 109, 3, 11, 5, 3, 2607051127494483, 6051133973121204, 3, 5, 5690066640175897, 3, 7, 97, 3, 13, 1897414915176061, 3, 37, 5, 3, 43, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27635 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27635 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 221081≤d) (hi : d<221337) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27635+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
