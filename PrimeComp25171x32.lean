import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 5, 3, 555582283595872, 13, 3, 5, 17, 3, 4754568468883111, 19, 3, 6793876107905026, 7, 3, 7761268787718105, 5, 3, 29, 79, 3, 5, 11, 3, 17, 1666618480208896, 3, 7, 449, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25171 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25171 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 201369≤d) (hi : d<201625) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25171+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
