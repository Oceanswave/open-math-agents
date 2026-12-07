import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 3, 223, 283, 3, 7, 5, 3, 12095110980370557, 11, 3, 5, 7, 3, 433, 461, 3, 491, 14224922684317402, 3, 11, 5, 3, 13, 113, 3, 5, 13612535784420804, 3, 14237041887809023, 31, 3, 109, 7, 3, 19, 5, 3, 293, 29, 3, 5, 11, 3, 157, 15132998251716253, 3, 7, 401, 3, 17, 5, 3, 11, 7, 3, 5, 37, 3, 389, 47, 3, 13, 7622819906775782]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32082 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32082 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 256657≤d) (hi : d<257169) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32082+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
