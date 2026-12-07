import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 139, 97, 3, 19, 5, 3, 4350004385032339, 4681639943891686, 3, 5, 11, 3, 7, 4809096302905417, 3, 107, 29, 3, 113, 5, 3, 11, 17, 3, 5, 1726898329505036, 3, 2109764570617159, 59, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22707 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22707 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 181657≤d) (hi : d<181913) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22707+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
