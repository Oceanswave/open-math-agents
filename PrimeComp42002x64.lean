import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 5, 3, 14146231892474072, 7, 3, 5, 17, 3, 13, 47, 3, 27216085581796984, 9747925497020932, 3, 157, 5, 3, 7, 127, 3, 5, 11, 3, 17, 7, 3, 83, 41, 3, 31, 5, 3, 11, 523, 3, 5, 29, 3, 7, 317, 3, 18914195050049614, 18124420105632077, 3, 263, 5, 3, 13, 353, 3, 5, 19, 3, 509, 11, 3, 47, 17, 3, 7, 5, 3, 25056747317941179]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42002 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42002 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 336017≤d) (hi : d<336529) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42002+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
