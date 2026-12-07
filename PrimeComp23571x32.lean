import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [269, 3, 5, 103, 3, 4100990593340165, 11, 3, 5545019109523083, 41, 3, 7, 5, 3, 2392080296666980, 19, 3, 5, 7, 3, 3207314778714516, 37, 3, 1185034780992796, 23, 3, 311, 5, 3, 6260547496864420, 349, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23571 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23571 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 188569≤d) (hi : d<188825) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23571+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
