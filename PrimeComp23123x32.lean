import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 5075264651190550, 3, 11, 7, 3, 41, 19, 3, 3806439229702695, 5, 3, 13, 1190305044250617, 3, 5, 17, 3, 7, 3066986300128959, 3, 4282851521617565, 2433032229572899, 3, 665842997236668, 5, 3, 43, 89, 3, 5, 5392483081913384]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23123 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23123 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 184985≤d) (hi : d<185241) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23123+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
