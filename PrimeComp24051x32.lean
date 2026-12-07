import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 199, 3, 223, 17, 3, 29, 71, 3, 6681997513715859, 5, 3, 7, 5475096521432261, 3, 5, 5349029406057518, 3, 13, 7, 3, 17, 53705584224810, 3, 6388931591781769, 5, 3, 19, 383, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24051 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24051 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 192409≤d) (hi : d<192665) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24051+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
