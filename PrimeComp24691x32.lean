import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 251, 5, 3, 7, 5400410394415646, 3, 5, 11, 3, 6173417450527040, 7, 3, 257, 6640128593455609, 3, 19, 5, 3, 11, 2678854956528718, 3, 5, 4046105927001216, 3, 7, 79, 3, 1163265266467794, 17, 3, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24691 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24691 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 197529≤d) (hi : d<197785) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24691+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
