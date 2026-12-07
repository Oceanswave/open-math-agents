import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 7520908862318675, 2107261298797562, 3, 2193564095932132, 23, 3, 17, 5, 3, 1419979054540557, 292647162503728, 3, 5, 11, 3, 13, 179, 3, 61, 7, 3, 5135618057536870, 5, 3, 11, 29, 3, 5, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26003 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26003 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 208025≤d) (hi : d<208281) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26003+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
