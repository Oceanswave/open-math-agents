import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [89, 5, 3, 19, 11, 3, 5, 313, 3, 179, 4816652237401245, 3, 7, 83, 3, 11, 5, 3, 13, 7, 3, 5, 19, 3, 3495549132975989, 79, 3, 4980070087096595, 412325467914950, 3, 29, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23507 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23507 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 188057≤d) (hi : d<188313) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23507+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
