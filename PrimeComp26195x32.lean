import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 8451184018767108, 3, 5, 17, 3, 179, 97, 3, 41, 29, 3, 7, 5, 3, 307, 277, 3, 5, 7, 3, 13, 11, 3, 37, 47, 3, 31, 5, 3, 3382159085578864, 3679948265484854]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26195 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26195 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 209561≤d) (hi : d<209817) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26195+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
