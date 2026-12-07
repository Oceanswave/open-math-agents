import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 31, 3, 5, 7, 3, 11, 19054137857820960, 3, 29, 17, 3, 113, 5, 3, 37, 15621584912112303, 3, 5, 79, 3, 491, 11413450583900257, 3, 13, 7, 3, 17, 5, 3, 109, 22447246510946400, 3, 5, 3401297918043877, 3, 16316476354068998, 13, 3, 7, 27031370333796915, 3, 41, 5, 3, 179, 7, 3, 5, 18857909440460118, 3, 16638015155645190, 37, 3, 12839237991251338, 107, 3, 22546730094040159, 5, 3, 7, 11, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37970 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37970 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 303761≤d) (hi : d<304273) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37970+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
