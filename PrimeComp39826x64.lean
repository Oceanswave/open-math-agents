import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 5, 3, 7124127976925845, 19, 3, 5, 43, 3, 7, 421, 3, 29855697674907211, 13, 3, 32177471837141283, 5, 3, 151, 11, 3, 5, 1169415015083629, 3, 17564037796753016, 3320988628009303, 3, 16666164110447845, 21668438331389279, 3, 7, 5, 3, 6223992353347943, 23986291611679569, 3, 5, 7, 3, 13, 17, 3, 19, 467, 3, 37, 5, 3, 26683015794062730, 149, 3, 5, 11, 3, 12158112519437902, 18507071441475306, 3, 17, 7, 3, 21784596693027888, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39826 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39826 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 318609≤d) (hi : d<319121) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39826+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
