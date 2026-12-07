import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [8612915558128713, 3, 17, 5, 3, 29, 11, 3, 5, 19, 3, 181, 149, 3, 379, 7, 3, 11, 5, 3, 13, 193, 3, 5, 9089051552844410, 3, 131, 73, 3, 7, 2796824058246918, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27795 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27795 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 222361≤d) (hi : d<222617) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27795+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
