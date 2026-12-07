import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [89, 3, 389, 41, 3, 37, 5, 3, 7, 11, 3, 5, 32178122103258370, 3, 127, 7, 3, 20420166452409328, 20681416418704630, 3, 11, 5, 3, 10329176989011957, 173, 3, 5, 179, 3, 7, 17, 3, 13, 197, 3, 29, 5, 3, 557, 19, 3, 5, 11, 3, 41, 13, 3, 17, 16366955897447493, 3, 7, 5, 3, 11, 32894601132516127, 3, 5, 7, 3, 211, 25515523736493821, 3, 67, 25926442262759245]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42642 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42642 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 341137≤d) (hi : d<341649) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42642+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
