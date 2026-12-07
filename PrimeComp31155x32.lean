import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [47, 3, 1557157613673018, 5, 3, 71, 89, 3, 5, 29, 3, 4486137235261921, 11, 3, 13, 7, 3, 3989293887300967, 5, 3, 461, 443, 3, 5, 11341943016793030, 3, 7192829626067981, 13, 3, 7, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31155 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31155 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 249241≤d) (hi : d<249497) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31155+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
