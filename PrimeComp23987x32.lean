import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [127, 5, 3, 31, 825562510005622, 3, 5, 6331250369475831, 3, 13321258778916, 3860574780541428, 3, 37, 101, 3, 7, 5, 3, 181, 11, 3, 5, 7, 3, 47, 514621869549476, 3, 2066173445731509, 2062836100918446, 3, 11, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23987 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23987 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 191897≤d) (hi : d<192153) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23987+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
