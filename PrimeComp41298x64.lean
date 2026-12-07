import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 163, 33205423723272382, 3, 5, 26735031189207114, 3, 7, 47, 3, 11, 563, 3, 17, 5, 3, 37, 383, 3, 5, 31, 3, 16264026622532735, 13, 3, 311, 269, 3, 7, 5, 3, 28787012788728906, 11, 3, 5, 7, 3, 30268631760430564, 6771576976710540, 3, 43, 29367405029199271, 3, 11, 5, 3, 353, 17, 3, 5, 743041358758130, 3, 19, 37, 3, 47, 7, 3, 15654955828025214, 5, 3, 409, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41298 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41298 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 330385≤d) (hi : d<330897) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41298+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
