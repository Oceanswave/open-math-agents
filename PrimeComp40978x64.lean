import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 137, 3, 37, 5, 3, 29601013030041673, 26982249858760148, 3, 5, 17, 3, 7, 353, 3, 14013071432596084, 29, 3, 13, 5, 3, 241, 11, 3, 5, 223, 3, 17, 251, 3, 19, 13, 3, 7, 5, 3, 5427314026566688, 14892507288643649, 3, 5, 7, 3, 107, 23155848060263152, 3, 29, 47, 3, 59, 5, 3, 61, 33556303501586335, 3, 5, 11, 3, 13, 233, 3, 569, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40978 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40978 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 327825≤d) (hi : d<328337) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40978+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
