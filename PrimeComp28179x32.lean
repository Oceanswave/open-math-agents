import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 7, 1433960213660076, 3, 19, 463, 3, 73, 5, 3, 109, 1859602645124113, 3, 5, 47, 3, 9722993496495789, 11, 3, 433, 10666953192337081, 3, 7, 5, 3, 13, 29, 3, 5, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28179 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28179 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 225433≤d) (hi : d<225689) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28179+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
