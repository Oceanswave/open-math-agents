import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11605534431177936, 1812229666747480, 3, 5, 7, 3, 19, 3408224177139117, 3, 113, 59, 3, 7827156589755731, 5, 3, 467, 31, 3, 5, 17, 3, 191, 9255846729071100, 3, 4009000360732938, 7, 3, 163, 5, 3, 13, 43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30515 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30515 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 244121≤d) (hi : d<244377) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30515+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
