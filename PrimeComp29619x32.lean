import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [211, 3, 23, 13, 3, 4998181189844619, 347, 3, 11, 5, 3, 7, 223, 3, 5, 954408908671031, 3, 2590175913697594, 7, 3, 67, 59, 3, 11635873323253622, 5, 3, 11040342045176602, 487, 3, 5, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29619 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29619 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 236953≤d) (hi : d<237209) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29619+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
