import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 12081451413560516, 3, 5, 23, 3, 13, 7, 3, 349, 277, 3, 12827356059984524, 5, 3, 29, 7492958463050980, 3, 5, 13, 3, 7, 7964460228965025, 3, 37, 11, 3, 19, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29523 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29523 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 236185≤d) (hi : d<236441) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29523+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
