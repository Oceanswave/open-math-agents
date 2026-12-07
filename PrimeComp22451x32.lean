import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [293, 53, 3, 4330615827895061, 7, 3, 5031654952290989, 5, 3, 47, 2752638152984700, 3, 5, 29, 3, 11, 5030642352922835, 3, 7, 67, 3, 13, 5, 3, 1562649675891297, 7, 3, 5, 5455439835118469, 3, 5709956544024238, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22451 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22451 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 179609≤d) (hi : d<179865) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22451+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
