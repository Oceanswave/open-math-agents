import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5037283281640275, 3, 5971981392386866, 5, 3, 31, 193, 3, 5, 17, 3, 7, 6903299944319062, 3, 13, 11, 3, 6597568057012471, 5, 3, 19, 1598523289527632, 3, 5, 131, 3, 11, 13, 3, 431, 197, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24915 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24915 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 199321≤d) (hi : d<199577) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24915+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
