import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 14865888968582341, 3, 43, 5, 3, 23325708662725016, 7, 3, 5, 53, 3, 7433411039035713, 11, 3, 19, 17, 3, 23, 5, 3, 7, 20274444663278666, 3, 5, 137, 3, 5614869248821798, 7, 3, 487, 13649429405337428, 3, 17, 5, 3, 139, 29, 3, 5, 109, 3, 7, 19676358865215163, 3, 7807052565400128, 11, 3, 7001019536544653, 5, 3, 71, 13, 3, 5, 251, 3, 11, 443, 3, 181, 41, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36434 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36434 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 291473≤d) (hi : d<291985) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36434+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
