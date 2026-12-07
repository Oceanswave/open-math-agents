import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 6278326095157019, 5, 3, 17, 11, 3, 5, 19, 3, 41, 179, 3, 337, 103, 3, 7, 5, 3, 367, 389, 3, 5, 7, 3, 223, 1684917748982072, 3, 13, 19760704618904011, 3, 13624165535423865, 5, 3, 37, 6346744054052448, 3, 5, 11, 3, 23, 13, 3, 131, 7, 3, 19, 5, 3, 11, 47, 3, 5, 499, 3, 17, 29, 3, 7, 14417579489510821, 3, 31, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34066 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34066 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 272529≤d) (hi : d<273041) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34066+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
