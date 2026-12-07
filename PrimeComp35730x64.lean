import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4167226216862204, 3, 11, 5, 3, 263, 17, 3, 5, 23, 3, 7, 5775133630952325, 3, 6886618382863613, 13, 3, 9637045335764430, 5, 3, 11295459772844997, 20373166260548519, 3, 5, 11, 3, 11698256987849591, 41, 3, 12797512972222392, 523, 3, 7, 5, 3, 11, 22222119335503759, 3, 5, 7, 3, 13, 419, 3, 137, 29, 3, 79, 5, 3, 197, 15591702627330625, 3, 5, 13, 3, 12979549862102197, 11, 3, 89, 7, 3, 43, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35730 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35730 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 285841≤d) (hi : d<286353) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35730+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
