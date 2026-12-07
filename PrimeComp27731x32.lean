import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5875096835163266, 61, 3, 5633939935762014, 11, 3, 13, 5, 3, 7, 31, 3, 5, 6816704220856856, 3, 11, 7, 3, 73, 13, 3, 53, 5, 3, 2670142431973354, 233, 3, 5, 9992920313743839, 3, 7, 41]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27731 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27731 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 221849≤d) (hi : d<222105) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27731+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
