import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 17, 3, 31, 8434814939453696, 3, 1603463653643971, 7, 3, 47, 5, 3, 7029038800955502, 11, 3, 5, 5573370667178537, 3, 17, 2063793287538396, 3, 7, 59, 3, 11, 5, 3, 7289158338584892, 7, 3, 5, 2644842936571697]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26963 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26963 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 215705≤d) (hi : d<215961) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26963+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
