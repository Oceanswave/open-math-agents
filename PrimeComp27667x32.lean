import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 11, 3, 19, 13, 3, 10435005453837161, 5484286898740381, 3, 7, 5, 3, 11, 71, 3, 5, 7, 3, 1995341081396882, 2732329501775192, 3, 23, 19, 3, 48739044585064, 5, 3, 17, 67, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27667 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27667 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 221337≤d) (hi : d<221593) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27667+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
