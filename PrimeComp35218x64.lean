import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 139, 9812116759659172, 3, 910021669209478, 5, 3, 13, 11, 3, 5, 8618821008818204, 3, 6571859148826318, 14528616240167778, 3, 251, 61, 3, 7, 5, 3, 15965921571780847, 257, 3, 5, 7, 3, 457, 37, 3, 19805406324150109, 7389681852680746, 3, 19, 5, 3, 89, 23, 3, 5, 11, 3, 7789354906208740, 2599857843659766, 3, 13, 7, 3, 67, 5, 3, 11, 19, 3, 5, 31, 3, 43, 13, 3, 7, 15068873685166753, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35218 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35218 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 281745≤d) (hi : d<282257) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35218+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
