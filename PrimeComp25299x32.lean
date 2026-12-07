import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6363860665199486, 3, 1649504088114033, 41, 3, 7, 4254027044760260, 3, 193, 5, 3, 1184853169629224, 7, 3, 5, 53, 3, 63451482430284, 337, 3, 13, 23, 3, 7650814876660178, 5, 3, 7, 11, 3, 5, 97, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25299 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25299 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 202393≤d) (hi : d<202649) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25299+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
