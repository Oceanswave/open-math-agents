import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [21028534358563763, 11, 3, 7, 5, 3, 79, 2675654401619110, 3, 5, 7, 3, 11, 19, 3, 109, 157, 3, 17, 5, 3, 13, 31, 3, 5, 29, 3, 23980045973314929, 28920795531030475, 3, 31788169676249217, 7, 3, 43, 5, 3, 389, 197, 3, 5, 15708071459786537, 3, 23, 22430808486182180, 3, 7, 47, 3, 163, 5, 3, 19, 7, 3, 5, 18782136139978052, 3, 3619721566268329, 307, 3, 13, 223, 3, 467]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40274 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40274 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 322193≤d) (hi : d<322705) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40274+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
