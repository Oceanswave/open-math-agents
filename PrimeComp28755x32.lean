import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 29, 5, 3, 10677689873676066, 11827569617510271, 3, 5, 13, 3, 17, 8946519559924274, 3, 7, 23, 3, 37, 5, 3, 211, 7, 3, 5, 7112161751949705, 3, 193, 1822353279465240, 3, 4928651023430136, 11910288012613899, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28755 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28755 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 230041≤d) (hi : d<230297) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28755+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
