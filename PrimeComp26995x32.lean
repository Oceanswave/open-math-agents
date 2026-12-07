import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 31, 3, 23, 61, 3, 337, 5, 3, 7, 19, 3, 5, 11, 3, 281, 7, 3, 6090686464887491, 17, 3, 29, 5, 3, 11, 113, 3, 5, 41, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26995 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26995 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 215961≤d) (hi : d<216217) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26995+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
