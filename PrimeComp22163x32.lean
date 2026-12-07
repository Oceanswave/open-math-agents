import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 233, 3, 383, 581007501983753, 3, 11, 17, 3, 89, 5, 3, 7, 2772949492490194, 3, 5, 711855910394629, 3, 61, 7, 3, 4039294487688812, 4682817680365118, 3, 17, 5, 3, 167, 11, 3, 5, 4009712502616318]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22163 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22163 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 177305≤d) (hi : d<177561) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22163+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
