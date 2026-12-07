import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 34338545407661576, 13, 3, 5, 29678306266461747, 3, 20043540699053155, 11, 3, 11002384529586501, 7, 3, 17, 5, 3, 17146198446385238, 6849221459608923, 3, 5, 37, 3, 131, 11778688505169917, 3, 7, 36505311258952121, 3, 13, 5, 3, 53, 7, 3, 5, 47, 3, 23411583162436632, 229, 3, 269, 11, 3, 43, 5, 3, 7, 17, 3, 5, 23, 3, 11, 7, 3, 31735578906039789, 3410945886700697, 3, 463, 5, 3, 30015743846589539, 577, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41554 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41554 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 332433≤d) (hi : d<332945) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41554+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
