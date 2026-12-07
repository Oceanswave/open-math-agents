import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5695931410119476, 73, 3, 2382439263208239, 5, 3, 19, 4707041596033795, 3, 5, 23, 3, 7, 7711453734110897, 3, 7849291783186068, 11, 3, 183631535057890, 5, 3, 2690872672416351, 2300085747194264, 3, 5, 19, 3, 11, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26067 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26067 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 208537≤d) (hi : d<208793) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26067+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
