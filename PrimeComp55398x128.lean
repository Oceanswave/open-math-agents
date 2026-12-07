import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 11, 13, 3, 5, 7, 3, 66213753863933303, 47, 3, 37749016781083785, 67412421177190638, 3, 37, 5, 3, 193, 73, 3, 5, 18891560948959706, 3, 30801759443399934, 11, 3, 31, 7, 3, 13, 5, 3, 19, 397, 3, 5, 67, 3, 17242227557091279, 29, 3, 7, 13, 3, 71, 5, 3, 38417411992619047, 7, 3, 5, 19, 3, 52014402289143356, 547, 3, 47, 11, 3, 487, 5, 3, 7, 79865663164083004, 3, 5, 577, 3, 11, 7, 3, 32343152638229534, 39551589034830918, 3, 65799909686426058, 5, 3, 83, 379, 3, 5, 13, 3, 7, 59, 3, 72545610923368150, 11706819870602706, 3, 19, 5, 3, 17, 557, 3, 5, 29103984606188963, 3, 23, 113, 3, 11, 69543871703205168, 3, 7, 5, 3, 13, 19, 3, 5, 7, 3, 11306934573681362, 101, 3, 56812194902848808, 32850129482924876, 3, 31, 5, 3, 541, 11, 3, 5, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55398 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 443185≤d) (hi : d<444209) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55398+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
