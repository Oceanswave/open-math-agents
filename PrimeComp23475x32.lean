import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [67, 3, 7, 5, 3, 23, 37, 3, 5, 7, 3, 13, 3192144845692636, 3, 11, 6360372923912388, 3, 71, 5, 3, 101, 17, 3, 5, 13, 3, 229, 4129453954151444, 3, 59, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23475 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23475 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 187801≤d) (hi : d<188057) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23475+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
