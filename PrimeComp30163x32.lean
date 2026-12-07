import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5485434595625233, 7553872273883121, 3, 1071661890143976, 5, 3, 5276876722950354, 59, 3, 5, 13624238919967115, 3, 7, 11, 3, 19, 13929789876845964, 3, 89, 5, 3, 113, 6642234732025951, 3, 5, 12759781526326204, 3, 149, 3911498582407387, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30163 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30163 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 241305≤d) (hi : d<241561) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30163+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
