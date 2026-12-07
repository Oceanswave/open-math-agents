import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 73, 5, 3, 5737720957929151, 487, 3, 5, 13, 3, 59, 173, 3, 7, 17, 3, 19, 5, 3, 113, 7, 3, 5, 97, 3, 5979437884640657, 25001325179163747, 3, 53, 11, 3, 17, 5, 3, 7, 19, 3, 5, 13164781370001322, 3, 11, 7, 3, 199, 223, 3, 16278374946533327, 5, 3, 22341271655812591, 43, 3, 5, 7135606350307320, 3, 7, 15569407631562460, 3, 23, 22623719102558171, 3, 137, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36946 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36946 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 295569≤d) (hi : d<296081) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36946+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
