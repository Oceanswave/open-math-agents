import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2966880748577928, 13798564184785197, 3, 173, 5, 3, 12505623796509929, 9568875133821090, 3, 5, 13, 3, 7, 67, 3, 11, 109, 3, 5266164184633533, 5, 3, 19, 7480618167589005, 3, 5, 14863098354524574, 3, 13151368601169834, 401, 3, 3038508361350282, 349]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30899 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30899 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 247193≤d) (hi : d<247449) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30899+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
