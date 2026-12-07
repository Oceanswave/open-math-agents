import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 13, 7, 3, 151, 5, 3, 163, 17, 3, 5, 31654527983225056, 3, 19, 13, 3, 7, 139, 3, 89, 5, 3, 79, 7, 3, 5, 46446048406158089, 3, 337, 41, 3, 457, 11, 3, 31, 5, 3, 7, 197, 3, 5, 45637936581474073, 3, 11, 7, 3, 19901885129655283, 16779670129398634, 3, 577, 5, 3, 283, 13, 3, 5, 46351367654583016, 3, 7, 17, 3, 29, 31749286098626529, 3, 419, 5, 3, 23, 29929608547073489, 3, 5, 14712744847368324, 3, 157, 28106453359202339, 3, 11, 16810971138378857, 3, 7, 5, 3, 15349877429363621, 359, 3, 5, 7, 3, 35793024928031054, 19, 3, 13280242740565727, 13, 3, 312724990620734, 5, 3, 31881187566697466, 11, 3, 5, 43, 3, 349, 353, 3, 47, 7, 3, 11, 5, 3, 383, 23, 3, 5, 173, 3, 13, 29, 3, 7, 17118367410186952, 3, 271, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46182 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46182 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 369457≤d) (hi : d<370481) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46182+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
