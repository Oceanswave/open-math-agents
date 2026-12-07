import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 11, 3, 53, 13, 3, 2435232842567402, 167, 3, 157, 5, 3, 7, 17, 3, 5, 173, 3, 7068312184267547, 7, 3, 526972760300483, 1034294100370188, 3, 7494707421595639, 5, 3, 23, 71, 3, 5, 89]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25523 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25523 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 204185≤d) (hi : d<204441) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25523+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
