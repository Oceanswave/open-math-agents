import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 170891483779808, 17, 3, 313, 7, 3, 1059729437482895, 5, 3, 13, 422958552341090, 3, 5, 6449374189159975, 3, 181, 47, 3, 7, 11, 3, 41, 5, 3, 113, 7, 3, 5, 229, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25075 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25075 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 200601≤d) (hi : d<200857) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25075+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
