import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [61, 5, 3, 13, 29, 3, 5, 11, 3, 37, 181, 3, 3262304213082011, 7, 3, 2304315624042317, 5, 3, 11, 73, 3, 5, 71, 3, 3602132146906137, 359, 3, 7, 313, 3, 2445575543030085, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22547 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22547 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 180377≤d) (hi : d<180633) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22547+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
