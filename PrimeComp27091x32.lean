import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 73, 5, 3, 1931677893793217, 7, 3, 5, 431, 3, 19, 157, 3, 29, 9442277616379159, 3, 37, 5, 3, 7, 107, 3, 5, 23, 3, 53, 7, 3, 11, 19, 3, 61]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27091 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27091 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 216729≤d) (hi : d<216985) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27091+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
