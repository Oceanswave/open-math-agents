import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 5, 740163221496267, 3, 19926242450841798, 11, 3, 7, 1774564952212246, 3, 67, 5, 3, 23, 7, 3, 5, 379, 3, 313, 317, 3, 31, 269, 3, 13, 5, 3, 7, 2359118647769178, 3, 5, 179, 3, 9849080777901515, 7, 3, 19, 11, 3, 157, 5, 3, 59, 421, 3, 5, 13170043746080969, 3, 7, 17, 3, 37, 31, 3, 127, 5, 3, 4636366024478474, 23, 3, 5, 523]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37266 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37266 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 298129≤d) (hi : d<298641) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37266+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
