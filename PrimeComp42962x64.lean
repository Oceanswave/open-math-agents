import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [31, 5, 3, 7, 19, 3, 5, 379, 3, 25360663313215861, 7, 3, 59, 27881117350634153, 3, 37743112548345559, 5, 3, 37, 11, 3, 5, 23, 3, 7, 7953444192732303, 3, 6617816111266087, 239, 3, 11, 5, 3, 17, 29, 3, 5, 13, 3, 463, 4141119928346607, 3, 19, 149, 3, 7, 5, 3, 181, 223, 3, 5, 7, 3, 43, 37, 3, 25957469086985373, 25860472713540041, 3, 39155840465001385, 5, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42962 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42962 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 343697≤d) (hi : d<344209) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42962+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
