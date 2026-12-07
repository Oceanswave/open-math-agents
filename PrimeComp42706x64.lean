import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 149, 5, 3, 4877726087885790, 449, 3, 5, 31, 3, 2435793005648251, 11, 3, 19, 7, 3, 28049275611066128, 5, 3, 139, 13, 3, 5, 79, 3, 23, 103, 3, 7, 29, 3, 229, 5, 3, 17, 7, 3, 5, 18504783858208662, 3, 569, 281, 3, 1128498738610548, 11, 3, 13, 5, 3, 7, 2953017563047122, 3, 5, 8877863299809338, 3, 11, 7, 3, 29, 13, 3, 163, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42706 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42706 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 341649≤d) (hi : d<342161) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42706+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
