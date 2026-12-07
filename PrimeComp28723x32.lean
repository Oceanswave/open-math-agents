import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 23, 11, 3, 7, 5, 3, 2269428578805366, 2228280130920846, 3, 5, 7, 3, 11, 2910707230157806, 3, 223, 43, 3, 10416409368786563, 5, 3, 10374205340748654, 41, 3, 5, 17, 3, 13, 5995216858362915, 3, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28723 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28723 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 229785≤d) (hi : d<230041) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28723+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
