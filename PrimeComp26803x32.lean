import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 9035865824365661, 43, 3, 498834170212593, 5, 3, 5843753506454721, 11, 3, 5, 13, 3, 7, 61, 3, 41, 2500167782970716, 3, 11, 5, 3, 67, 317, 3, 5, 71, 3, 47, 6436299709921462, 3, 4962805026922424]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26803 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26803 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 214425≤d) (hi : d<214681) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26803+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
