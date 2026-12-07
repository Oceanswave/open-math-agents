import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 293, 3, 7, 113, 3, 47, 17, 3, 13, 5, 3, 13575877759382990, 23, 3, 5, 19, 3, 233, 313, 3, 11, 13, 3, 7, 5, 3, 71, 4866131539232825, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30067 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30067 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 240537≤d) (hi : d<240793) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30067+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
