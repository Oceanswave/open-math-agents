import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2877988967154228, 3, 17, 43, 3, 181, 7, 3, 3931296022139934, 5, 3, 23, 4411959175054968, 3, 5, 7245110932222520, 3, 11121737714028429, 29, 3, 7, 11749409090047630, 3, 13212040211735172, 5, 3, 149, 7, 3, 5, 31, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31059 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31059 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 248473≤d) (hi : d<248729) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31059+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
