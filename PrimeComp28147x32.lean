import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 23, 3, 113, 10757553809814936, 3, 17, 7781046938608144, 3, 159118904006068, 5, 3, 7, 5462489164634714, 3, 5, 11, 3, 13, 7, 3, 180217645722013, 179, 3, 23, 5, 3, 11, 53, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28147 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28147 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 225177≤d) (hi : d<225433) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28147+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
