import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7955160650561329, 3, 67, 5, 3, 9928733383312249, 449, 3, 5, 179, 3, 6240550420953390, 83, 3, 2001571721835941, 29, 3, 7, 5, 3, 283, 43, 3, 5, 7, 3, 12729837101034852, 131, 3, 11, 11281709480896083, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29235 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29235 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 233881≤d) (hi : d<234137) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29235+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
