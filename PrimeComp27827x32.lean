import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 5, 3, 67, 7, 3, 5, 11, 3, 83, 43, 3, 3164137223188827, 283, 3, 19, 5, 3, 7, 367, 3, 5, 623230720759822, 3, 97, 7, 3, 13, 1864381182456128, 3, 1660582377237669, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27827 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27827 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 222617≤d) (hi : d<222873) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27827+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
