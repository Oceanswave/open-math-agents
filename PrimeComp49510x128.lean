import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 431, 13, 3, 127, 11, 3, 7, 5, 3, 421, 19, 3, 5, 7, 3, 11, 11423650176070563, 3, 37, 103, 3, 47, 5, 3, 53, 139, 3, 5, 23, 3, 251, 307, 3, 61941257371135295, 7, 3, 52636052418970343, 5, 3, 29, 13, 3, 5, 109, 3, 7708280382942847, 17, 3, 7, 521, 3, 23, 5, 3, 31, 7, 3, 5, 541, 3, 227, 61459256452464038, 3, 17, 54245129259152632, 3, 13, 5, 3, 7, 11, 3, 5, 89, 3, 173, 7, 3, 51514909934682442, 13, 3, 11, 5, 3, 43, 31, 3, 5, 419, 3, 7, 79, 3, 18101780114180355, 67, 3, 229, 5, 3, 15736783923952785, 137, 3, 5, 11, 3, 13, 45891807283272276, 3, 60183181175186067, 71, 3, 7, 5, 3, 11, 47, 3, 5, 7, 3, 23, 53102880034512761, 3, 53601258233381910, 19, 3, 29]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 49510 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp49510 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 396081≤d) (hi : d<397105) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<49510+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
