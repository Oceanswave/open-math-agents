import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 37, 3, 163, 1573824750217506, 3, 19, 11, 3, 7, 5, 3, 239, 167, 3, 5, 7, 3, 11, 23, 3, 139, 8742141624435861, 3, 13, 5, 3, 1300038767041744, 59, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31027 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31027 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 248217≤d) (hi : d<248473) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31027+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
