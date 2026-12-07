import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [127, 3, 5, 18527533429770190, 3, 22168002670425777, 16130018956021050, 3, 17, 7, 3, 13, 5, 3, 37, 223, 3, 5, 10479378691844000, 3, 11, 22344926807299258, 3, 7, 13, 3, 11916766918111022, 5, 3, 19, 7, 3, 5, 67, 3, 307, 16323635079245625, 3, 479, 831288345402865, 3, 313, 5, 3, 7, 43, 3, 5, 19, 3, 13, 7, 3, 11, 23, 3, 4055356757292156, 5, 3, 17, 59, 3, 5, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36306 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36306 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 290449≤d) (hi : d<290961) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36306+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
