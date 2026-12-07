import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 17558357113377729, 5, 3, 13, 11001565374209292, 3, 5, 163, 3, 11, 19, 3, 37, 29054158875787990, 3, 7, 5, 3, 157, 29, 3, 5, 7, 3, 6549238325850104, 17, 3, 9322123047925772, 53, 3, 227, 5, 3, 38361757443312602, 43, 3, 5, 193, 3, 35033376752419156, 149, 3, 11, 7, 3, 223, 5, 3, 19, 37, 3, 5, 463, 3, 31541528559718858, 13, 3, 7, 61, 3, 457, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43410 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43410 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 347281≤d) (hi : d<347793) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43410+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
