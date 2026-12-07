import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 3, 19, 421, 3, 11, 5, 3, 7, 37, 3, 5, 73, 3, 989491641167687, 7, 3, 8021416670650141, 31, 3, 349, 5, 3, 113, 13, 3, 5, 11, 3, 7, 1750286065605185, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28467 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28467 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 227737≤d) (hi : d<227993) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28467+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
