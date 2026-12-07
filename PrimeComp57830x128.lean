import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [10359919230859302, 11, 3, 5, 37938293687482378, 3, 17, 32220215678689149, 3, 3174652853529069, 7, 3, 11, 5, 3, 13, 67, 3, 5, 191, 3, 43, 181, 3, 7, 89726178178265857, 3, 257, 5, 3, 18969290775435358, 7, 3, 5, 11, 3, 61, 11485603794185191, 3, 38955139611560546, 17, 3, 653, 5, 3, 7, 139, 3, 5, 26382259216580830, 3, 19, 7, 3, 13, 571, 3, 17, 5, 3, 173, 37, 3, 5, 43, 3, 7, 11, 3, 479, 19, 3, 29, 5, 3, 149, 95684909987120435, 3, 5, 53, 3, 23, 90786091603637062, 3, 67362046590142444, 91145637457610814, 3, 7, 5, 3, 661, 17, 3, 5, 7, 3, 163, 61, 3, 24649705053199437, 11, 3, 71048261615770240, 5, 3, 31, 13, 3, 5, 75566197246871129, 3, 11, 5059637663392168, 3, 313, 7, 3, 109, 5, 3, 89, 131, 3, 5, 59291108231340767, 3, 94992948694618541, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57830 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<463665) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57830+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
