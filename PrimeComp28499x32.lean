import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5308421870057653, 41, 3, 107, 5, 3, 11, 4892360070880833, 3, 5, 79, 3, 17, 4632401199888160, 3, 5728939444313815, 157, 3, 7, 5, 3, 151, 401, 3, 5, 7, 3, 19, 11, 3, 5269647055850958, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28499 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28499 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 227993≤d) (hi : d<228249) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28499+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
