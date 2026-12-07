import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 19, 3, 14997713127721135, 13074447656946762, 3, 7, 41, 3, 8577663380422155, 5, 3, 37, 7, 3, 5, 800703143914429, 3, 149, 11718031133999778, 3, 67, 11, 3, 463, 5, 3, 7, 79, 3, 5, 43, 3, 11, 7, 3, 13, 47, 3, 17, 5, 3, 31, 61, 3, 5, 15715475782299394, 3, 7, 13, 3, 433, 53, 3, 10928160437068111, 5, 3, 12601641480779481, 19, 3, 5, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34642 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34642 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 277137≤d) (hi : d<277649) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34642+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
