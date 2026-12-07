import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 7, 13, 3, 19, 5, 3, 4633619447094993, 7, 3, 5, 83, 3, 73, 20959353853549542, 3, 233, 23, 3, 11776582128685330, 5, 3, 7, 19, 3, 5, 1456575501978309, 3, 13, 7, 3, 71, 11, 3, 1242540935577860, 5, 3, 10294798729203933, 8035407325000996, 3, 5, 13, 3, 7, 103, 3, 47, 379, 3, 2744120543254216, 5, 3, 20775581788847306, 20373146434999749, 3, 5, 41, 3, 29, 17, 3, 19, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34962 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34962 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 279697≤d) (hi : d<280209) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34962+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
