import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6868665196383405, 3, 299865943507678, 101, 3, 17, 5, 3, 13, 9416653451675984, 3, 5, 199, 3, 9253309036580029, 11, 3, 19, 23, 3, 7, 5, 3, 7360687301646947, 379, 3, 5, 7, 3, 263, 233, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27027 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27027 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 216217≤d) (hi : d<216473) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27027+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
