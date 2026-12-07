import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 7, 3, 367, 31, 3, 109, 5, 3, 101, 41, 3, 5, 5024232774377385, 3, 7, 1745317918999374, 3, 43, 19, 3, 4318668874137757, 5, 3, 2810101258250721, 149, 3, 5, 853315186643996, 3, 37, 1804307449471886]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 21971 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp21971 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 175769≤d) (hi : d<176025) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<21971+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
