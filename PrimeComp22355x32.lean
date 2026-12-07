import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 11, 3, 5, 153661591851652, 3, 1778721607826896, 1569602948547775, 3, 7, 3484823448552625, 3, 11, 5, 3, 19, 7, 3, 5, 17, 3, 23, 29, 3, 4983667953983118, 4901277212846284, 3, 2336921894442005, 5, 3, 7, 4298153017928820]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22355 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22355 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 178841≤d) (hi : d<179097) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22355+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
