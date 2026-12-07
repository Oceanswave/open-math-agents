import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 47171443008979331, 13, 3, 5, 7, 3, 11, 32401305766715318, 3, 503, 16725993794942291, 3, 19, 5, 3, 36722305249079009, 39837990984559056, 3, 5, 47, 3, 373, 79, 3, 28207655068986133, 7, 3, 13, 5, 3, 31, 19, 3, 5, 151, 3, 599, 547, 3, 7, 13, 3, 61, 5, 3, 32360063763467739, 7, 3, 5, 29, 3, 936334880084291, 17, 3, 103, 109, 3, 45173534692314497, 5, 3, 7, 11, 3, 5, 40771582607971549, 3, 13, 7, 3, 17, 27376508161022070, 3, 11, 5, 3, 23, 21628071166726095, 3, 5, 13, 3, 7, 239, 3, 20158983525860559, 24411434512076849, 3, 367, 5, 3, 12224370355267543, 227, 3, 5, 11, 3, 2823849219945733, 263, 3, 37, 461, 3, 7, 5, 3, 11, 43, 3, 5, 7, 3, 31803501616852252, 347, 3, 48393489525582016, 50361531020992440, 3, 67, 5, 3, 17, 23, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47206 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47206 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 377649≤d) (hi : d<378673) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47206+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
