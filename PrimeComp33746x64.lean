import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 17, 3, 109, 12238691129948527, 3, 11, 5, 3, 31, 13, 3, 5, 17984791166809596, 3, 23, 2675835044643993, 3, 17, 4960423575809435, 3, 7, 5, 3, 19, 43, 3, 5, 7, 3, 15069362350700511, 9909099118126444, 3, 181, 252069623212202, 3, 13, 5, 3, 11, 31, 3, 5, 19, 3, 9696276543694862, 15501340976943435, 3, 53, 7, 3, 101, 5, 3, 317, 113, 3, 5, 37, 3, 229, 11, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33746 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33746 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 269969≤d) (hi : d<270481) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33746+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
