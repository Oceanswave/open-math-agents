import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 181, 3, 7, 4588529711980977, 3, 11, 43, 3, 29, 5, 3, 239, 9339474343018247, 3, 5, 23, 3, 8805378930281936, 19, 3, 13, 2068421891846757, 3, 7, 5, 3, 7682754882104272, 11, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27443 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27443 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 219545≤d) (hi : d<219801) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27443+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
