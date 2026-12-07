import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 11, 3, 5, 3490913105671197, 3, 7, 59, 3, 5257970376048953, 3973239520571407, 3, 11, 5, 3, 23, 17, 3, 5, 53, 3, 6773748491432448, 551348156570546, 3, 6424387725673992, 6831185651518914, 3, 7, 5, 3, 311]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24499 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24499 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 195993≤d) (hi : d<196249) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24499+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
