import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 1064118351317564, 3, 7, 5, 3, 1628156554411234, 2053716550428531, 3, 5, 7, 3, 2804083407758057, 13, 3, 3603936861616526, 1654661658117109, 3, 41, 5, 3, 1665120786102206, 11, 3, 5, 29, 3, 23, 43, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22003 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22003 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 176025≤d) (hi : d<176281) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22003+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
