import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 3, 5, 2979045039588675, 3, 13, 5507405890141468, 3, 7, 181, 3, 29, 5, 3, 17, 7, 3, 5, 13, 3, 19, 23, 3, 5036525881012056, 11, 3, 173, 5, 3, 7, 5439687480505447, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23091 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23091 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 184729≤d) (hi : d<184985) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23091+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
