import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 5, 3, 7, 3939101142087106, 3, 5, 2305028172848633, 3, 29, 7, 3, 2540985186447016, 11, 3, 151, 5, 3, 19, 9246278240033965, 3, 5, 107, 3, 7, 10837505910164328, 3, 10748020011350899, 23, 3, 31]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28051 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28051 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 224409≤d) (hi : d<224665) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28051+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
