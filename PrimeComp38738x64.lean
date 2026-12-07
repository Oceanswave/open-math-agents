import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 479, 3, 29317172749520730, 15781160790066706, 3, 7, 17, 3, 21733119459604297, 5, 3, 41, 7, 3, 5, 389, 3, 23900332873291197, 11, 3, 43, 16134470641448256, 3, 17, 5, 3, 7, 900884365031473, 3, 5, 47, 3, 7710435569391437, 7, 3, 13, 23, 3, 31, 5, 3, 199, 557, 3, 5, 15896532668476448, 3, 7, 13, 3, 29651439973167563, 11, 3, 83, 5, 3, 23421157585530082, 17, 3, 5, 37, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38738 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38738 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 309905≤d) (hi : d<310417) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38738+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
