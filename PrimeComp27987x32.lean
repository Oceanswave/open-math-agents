import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [181, 3, 31, 2539488722841144, 3, 7, 5, 3, 37, 1591184719022434, 3, 5, 7, 3, 17, 83, 3, 4583726419202280, 9193174235719088, 3, 2067071038939494, 5, 3, 11, 23, 3, 5, 8286601911446929, 3, 1138514412964608, 53, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27987 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27987 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 223897≤d) (hi : d<224153) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27987+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
