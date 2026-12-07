import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 443, 3, 13, 43, 3, 7, 6320321187332057, 3, 1718618749426505, 5, 3, 167, 7, 3, 5, 13, 3, 23, 11, 3, 109, 6250535461223411, 3, 7633510371068778, 5, 3, 7, 239, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27187 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27187 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 217497≤d) (hi : d<217753) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27187+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
