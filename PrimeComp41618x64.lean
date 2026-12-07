import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 73, 3, 7, 433, 3, 17856124810790644, 97, 3, 23, 5, 3, 24400817524661099, 23017393276770845, 3, 5, 13, 3, 19, 26433879286546844, 3, 11, 43, 3, 7, 5, 3, 18611554675978176, 211, 3, 5, 7, 3, 14141649979922446, 17, 3, 22725152428501265, 19, 3, 151, 5, 3, 13, 11, 3, 5, 149, 3, 257, 136342101025574, 3, 17, 7, 3, 11, 5, 3, 101, 59, 3, 5, 17169098198669138, 3, 35576872463983765]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41618 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41618 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 332945≤d) (hi : d<333457) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41618+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
