import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17822067400705891, 3, 263, 15990802364149737, 3, 7, 107, 3, 17, 5, 3, 19002066070297915, 7, 3, 5, 11, 3, 29, 19, 3, 39420070309459297, 3659753672189903, 3, 53, 5, 3, 7, 30581538826708462, 3, 5, 139, 3, 37819761493706398, 7, 3, 13, 193, 3, 197, 5, 3, 71, 17, 3, 5, 311, 3, 7, 11, 3, 22670027902686702, 2376455719772352, 3, 43, 5, 3, 19, 41, 3, 5, 3653820255413170, 3, 36551748248092354, 18344497371692994]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42834 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42834 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 342673≤d) (hi : d<343185) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42834+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
