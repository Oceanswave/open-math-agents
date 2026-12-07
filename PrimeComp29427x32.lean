import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 11, 10872627327979398, 3, 241, 5, 3, 181, 11096204819936178, 3, 5, 3851096935267297, 3, 7, 7972282628493638, 3, 10715796411329139, 103, 3, 2831247549600413, 5, 3, 5965141198888053, 11, 3, 5, 101, 3, 71, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29427 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29427 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 235417≤d) (hi : d<235673) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29427+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
