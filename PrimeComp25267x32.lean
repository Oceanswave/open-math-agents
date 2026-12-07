import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 11, 181, 3, 23, 2685290912775000, 3, 19, 5, 3, 13, 17, 3, 5, 67, 3, 5969455490399007, 89, 3, 307, 7, 3, 31, 5, 3, 6143743192748238, 19, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25267 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25267 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 202137≤d) (hi : d<202393) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25267+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
