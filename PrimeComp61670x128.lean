import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 47157919136940564, 3, 5, 65169050910258535, 3, 7, 59, 3, 40466143349725861, 13, 3, 93386834852270188, 5, 3, 22667168294576228, 31, 3, 5, 79, 3, 211, 11, 3, 73, 17, 3, 7, 5, 3, 19, 29, 3, 5, 7, 3, 13, 77440865345693193, 3, 61, 41, 3, 17, 5, 3, 103422905011705147, 9358077074405957, 3, 5, 13, 3, 43, 69696196374702235, 3, 5183398517825899, 7, 3, 90600476710383617, 5, 3, 29, 479, 3, 5, 74827641634145370, 3, 11, 69313806040028561, 3, 7, 151, 3, 114684299657763397, 5, 3, 13, 7, 3, 5, 61076946992201823, 3, 41, 23, 3, 271, 20657253425254575, 3, 19, 5, 3, 7, 71, 3, 5, 43, 3, 17500420097051986, 7, 3, 11, 61, 3, 263, 5, 3, 23, 19, 3, 5, 31, 3, 7, 46907791883343868, 3, 13, 50317220657297451, 3, 103, 5, 3, 653, 11, 3, 5, 64483219406979913, 3, 1477741953630798, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61670 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61670 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 493361≤d) (hi : d<494385) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61670+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
