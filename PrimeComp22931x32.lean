import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 383, 3, 530555988257638, 17, 3, 909904347124963, 5, 3, 13, 223, 3, 5, 173, 3, 2013434588496298, 5659184373607464, 3, 409045943793058, 11, 3, 7, 5, 3, 409, 103, 3, 5, 7, 3, 11, 6012282740752543]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22931 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22931 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 183449≤d) (hi : d<183705) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22931+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
