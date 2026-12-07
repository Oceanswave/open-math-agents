import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 109, 311, 3, 5, 211, 3, 11, 17, 3, 331, 7, 3, 4696942336159339, 5, 3, 53, 19, 3, 5, 13, 3, 47, 137, 3, 7, 1045674745648520, 3, 283, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23283 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23283 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 186265≤d) (hi : d<186521) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23283+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
