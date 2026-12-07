import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 5, 43, 3, 229, 2664398252987477, 3, 61, 4326233836703262, 3, 7, 5, 3, 157, 73, 3, 5, 7, 3, 251, 5507811902634287, 3, 11, 223, 3, 13, 5, 3, 5493591301912193, 4791422593652817, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26931 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26931 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 215449≤d) (hi : d<215705) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26931+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
