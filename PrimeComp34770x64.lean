import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 12022290154280828, 5, 3, 7, 13068300025425639, 3, 5, 3676536456393371, 3, 71, 7, 3, 17, 421, 3, 397, 5, 3, 20922667942172271, 21047411958242851, 3, 5, 21511270951887165, 3, 7, 11, 3, 12657857450374330, 199, 3, 139, 5, 3, 383, 307, 3, 5, 13, 3, 20235866406737068, 10712246573615571, 3, 41, 19, 3, 7, 5, 3, 19468939253314598, 47, 3, 5, 7, 3, 19386612403427766, 8186659941975931, 3, 79, 11, 3, 59, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34770 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34770 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 278161≤d) (hi : d<278673) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34770+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
