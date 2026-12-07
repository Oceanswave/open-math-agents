import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [67, 3, 17, 7, 3, 19, 43, 3, 83, 5, 3, 13, 73, 3, 5, 41, 3, 7, 11, 3, 4096731475842186, 2697077039078632, 3, 31, 5, 3, 4738579926188641, 157, 3, 5, 1021766668692318, 3, 23, 13926580293569146, 3, 359086483176693, 17, 3, 7, 5, 3, 12133481546282985, 53, 3, 5, 7, 3, 5497484957494928, 37, 3, 13, 11, 3, 17, 5, 3, 41, 13931991002620682, 3, 5, 9492419461878856, 3, 11, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31314 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31314 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 250513≤d) (hi : d<251025) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31314+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
