import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 643, 5, 3, 13, 66051302781378422, 3, 5, 17, 3, 227, 41, 3, 19, 11, 3, 7, 5, 3, 83, 61, 3, 5, 7, 3, 11, 43, 3, 353, 51303213069496407, 3, 5391535008565440, 5, 3, 7263918972578861, 29, 3, 5, 59, 3, 31, 37, 3, 13, 7, 3, 23, 5, 3, 23602763933691683, 44522379837670097, 3, 5, 523, 3, 37742543037970749, 13, 3, 7, 17, 3, 283, 5, 3, 29, 7, 3, 5, 73879360376452356, 3, 19, 31, 3, 24448682646443298, 211, 3, 17, 5, 3, 7, 11, 3, 5, 397, 3, 179, 7, 3, 38178469130412608, 19, 3, 11, 5, 3, 45513179308859673, 13, 3, 5, 439, 3, 7, 39234749073127526, 3, 457, 127, 3, 73653826576533796, 5, 3, 6771355261304591, 17, 3, 5, 11, 3, 23, 271, 3, 331, 167, 3, 7, 5, 3, 11, 48000923553824401, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52966 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52966 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 423729≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52966+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
