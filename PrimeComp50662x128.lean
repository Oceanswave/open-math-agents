import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 101, 3, 23, 397, 3, 13, 11, 3, 7, 5, 3, 56912390735477668, 37, 3, 5, 7, 3, 11, 13, 3, 21162716549992387, 71, 3, 32005750836419622, 5, 3, 26761963524181248, 17985507644684171, 3, 5, 37795639919347583, 3, 17, 33323158699617283, 3, 19, 7, 3, 587, 5, 3, 1467673635412825, 227, 3, 5, 509, 3, 21763176656532985, 23, 3, 7, 433, 3, 151, 5, 3, 199, 7, 3, 5, 179, 3, 263, 15979406684751652, 3, 61, 17, 3, 16628108934064785, 5, 3, 7, 11, 3, 5, 29, 3, 89, 7, 3, 67, 313, 3, 11, 5, 3, 37, 113, 3, 5, 47, 3, 7, 491, 3, 29794060621853037, 13, 3, 59, 5, 3, 101, 103, 3, 5, 11, 3, 34038268776207292, 33922397394030076, 3, 31, 19, 3, 7, 5, 3, 11, 17, 3, 5, 7, 3, 13, 37, 3, 33626112991947363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50662 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 405297≤d) (hi : d<406321) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50662+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
