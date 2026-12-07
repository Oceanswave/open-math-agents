import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 13, 12917172010842397, 3, 5, 7, 3, 127, 8986821955265318, 3, 11, 7530474997948360, 3, 14966579942262506, 5, 3, 491, 181, 3, 5, 23, 3, 10239194236782035, 61, 3, 173, 7, 3, 31, 5, 3, 41, 11, 3, 5, 6414741250380605, 3, 53, 13939706541514262, 3, 7, 4443552340457138, 3, 11, 5, 3, 277, 7, 3, 5, 29, 3, 19, 13, 3, 3168717992064238, 3749792878572005, 3, 14959902296222930, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35026 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35026 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 280209≤d) (hi : d<280721) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35026+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
