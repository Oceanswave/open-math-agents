import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 11509693342800379, 5, 3, 73, 7, 3, 5, 401, 3, 11, 163, 3, 43, 41, 3, 8694582475888220, 5, 3, 7, 23, 3, 5, 13, 3, 2589314032252620, 7, 3, 149, 47, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29715 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29715 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 237721≤d) (hi : d<237977) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29715+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
