import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 4489517613436466, 269, 3, 5, 9724680617675329, 3, 4308019122629976, 6614774450239681, 3, 7, 173, 3, 31, 5, 3, 13, 7, 3, 5, 223, 3, 29, 17, 3, 67, 47, 3, 443, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27603 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27603 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 220825≤d) (hi : d<221081) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27603+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
