import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 29, 277, 3, 5, 10400743896330599, 3, 7, 2554874661007606, 3, 31, 14892739045222036, 3, 173, 5, 3, 14515415746461819, 11, 3, 5, 17, 3, 13, 3354230584713189, 3, 73, 79, 3, 7, 5, 3, 419, 23, 3, 5, 7, 3, 17, 61, 3, 5861024595742455, 31, 3, 21502592386558676, 5, 3, 157, 24661273266653679, 3, 5, 11, 3, 59, 359, 3, 19, 7, 3, 27518312926613371, 5, 3, 11, 431, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38674 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38674 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 309393≤d) (hi : d<309905) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38674+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
