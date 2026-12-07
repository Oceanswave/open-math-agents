import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17823303808253306, 5, 3, 11, 7, 3, 5, 7380554501266674, 3, 13, 22688531325878448, 3, 61, 5157054720790671, 3, 9759685789717082, 5, 3, 7, 6237918593162563, 3, 5, 13, 3, 19, 7, 3, 14525713664162910, 157, 3, 8220634286893423, 5, 3, 31, 2799602535253803, 3, 5, 20316417460444078, 3, 7, 23, 3, 18165233618310350, 19, 3, 4718203414033580, 5, 3, 13, 27044804327043785, 3, 5, 59, 3, 20464133469299589, 83, 3, 13684668676339894, 11, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37906 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37906 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 303249≤d) (hi : d<303761) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37906+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
