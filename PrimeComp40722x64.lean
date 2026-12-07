import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11989629049607236, 3, 13, 7, 3, 167, 5, 3, 23, 8425940048290619, 3, 5, 17, 3, 27720742611359585, 11, 3, 7, 15334981700843061, 3, 397, 5, 3, 71, 7, 3, 5, 2647000514638022, 3, 17, 97, 3, 79, 571, 3, 19492884355719427, 5, 3, 7, 31, 3, 5, 24225520760587081, 3, 101, 7, 3, 24420633974305399, 11, 3, 439, 5, 3, 103, 13, 3, 5, 139, 3, 7, 27315007799486633, 3, 83, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40722 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40722 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 325777≤d) (hi : d<326289) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40722+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
