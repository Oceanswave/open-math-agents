import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 5, 3, 130381787774245, 31, 3, 5, 7, 3, 43, 7318101058823581, 3, 1396377003849523, 233, 3, 5102235590679721, 5, 3, 7378283505534758, 928094257711255, 3, 5, 893741607992480, 3, 107, 6174560846517890, 3, 11, 7, 3, 211, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24947 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24947 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 199577≤d) (hi : d<199833) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24947+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
