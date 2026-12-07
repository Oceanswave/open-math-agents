import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 5, 6033316428635165, 3, 4819606143235931, 3173183796231336, 3, 137, 7, 3, 11, 5, 3, 19, 107, 3, 5, 29, 3, 127, 83, 3, 7, 43, 3, 7693715845956080, 5, 3, 8278584611293441, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25491 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25491 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 203929≤d) (hi : d<204185) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25491+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
