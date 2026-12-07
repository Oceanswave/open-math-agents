import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [39640390930799341, 27835874389396436, 3, 9127440125920899, 35639391623972437, 3, 16029789452028638, 5, 3, 7, 31, 3, 5, 23, 3, 83, 7, 3, 18069108516398415, 42391095996078268, 3, 12566731705851078, 5, 3, 19, 8857560825011693, 3, 5, 18495403482345222, 3, 7, 11, 3, 13, 29, 3, 23, 5, 3, 17462171634750356, 12115764155769854, 3, 5, 17, 3, 35037029678012283, 13, 3, 197, 40408069157764974, 3, 7, 5, 3, 27134507329857156, 13234849341037210, 3, 5, 7, 3, 17, 167, 3, 29, 11, 3, 79, 5, 3, 22827412809911741, 53, 3, 5, 22685858115739224, 3, 11, 71, 3, 113, 7, 3, 19, 5, 3, 37, 13, 3, 5, 25052365295047914, 3, 181, 191, 3, 7, 17, 3, 26165543419479886, 5, 3, 38788930956110572, 7, 3, 5, 31, 3, 23, 359, 3, 11, 139, 3, 13, 5, 3, 7, 41, 3, 5, 107, 3, 223, 7, 3, 53, 13, 3, 7972736461430820, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44006 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44006 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 352049≤d) (hi : d<353073) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44006+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
