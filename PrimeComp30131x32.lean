import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [10842791935660283, 193, 3, 7, 491, 3, 53, 5, 3, 41, 7, 3, 5, 11, 3, 4013503101956905, 12020061949200299, 3, 29, 23, 3, 109, 5, 3, 7, 5428646883014949, 3, 5, 31, 3, 101, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30131 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30131 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 241049≤d) (hi : d<241305) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30131+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
