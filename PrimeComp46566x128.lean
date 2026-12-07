import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [401, 3, 5, 37, 3, 47, 23, 3, 13, 239, 3, 7, 5, 3, 191, 41, 3, 5, 7, 3, 32821092004846893, 13, 3, 11, 67, 3, 29, 5, 3, 19, 10010243345675832, 3, 5, 17, 3, 776778000904362, 30863134597697333, 3, 35356385153863785, 7, 3, 179, 5, 3, 3177899388932981, 11, 3, 5, 19, 3, 17, 139, 3, 7, 31, 3, 11, 5, 3, 359, 7, 3, 5, 233, 3, 51493998738077021, 59, 3, 18499754477195052, 349, 3, 509, 5, 3, 7, 23, 3, 5, 11, 3, 103, 7, 3, 22524596488847281, 17, 3, 13, 5, 3, 11, 73, 3, 5, 5281463638110983, 3, 7, 17011455179241409, 3, 23, 13, 3, 17, 5, 3, 26859306540667530, 19, 3, 5, 16650040448518238, 3, 313, 11, 3, 29, 37, 3, 7, 5, 3, 131, 24469386827757618, 3, 5, 7, 3, 13, 107, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46566 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46566 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 372529≤d) (hi : d<373553) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46566+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
