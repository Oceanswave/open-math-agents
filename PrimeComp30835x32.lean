import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11697638136723863, 11, 3, 6584608263255382, 17, 3, 137, 5, 3, 29, 5593724369379337, 3, 5, 8937296423740968, 3, 10362447853056309, 10109759477188539, 3, 14691036329543350, 7, 3, 13, 5, 3, 271, 12598486359448793, 3, 5, 1505677327817872, 3, 509169486697402]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30835 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30835 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 246681≤d) (hi : d<246937) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30835+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
