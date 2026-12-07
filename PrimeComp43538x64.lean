import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 131, 11, 3, 14378913679376336, 13, 3, 29, 5, 3, 8907473492954243, 31, 3, 5, 1576139928160518, 3, 17, 4715828127909064, 3, 23, 7, 3, 563, 5, 3, 97, 167, 3, 5, 20768235627807740, 3, 13, 37, 3, 7, 11, 3, 30699518377231089, 5, 3, 443, 7, 3, 5, 13, 3, 11, 157, 3, 107, 17, 3, 61, 5, 3, 7, 33137307776602197, 3, 5, 53, 3, 149]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43538 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43538 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 348305≤d) (hi : d<348817) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43538+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
