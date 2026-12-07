import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 331, 3, 7, 5, 3, 17, 13, 3, 5, 7, 3, 3947242694476017, 17116658683794012, 3, 31, 271, 3, 491, 5, 3, 113, 11, 3, 5, 353, 3, 233, 37, 3, 41, 7, 3, 11, 5, 3, 13167360948967453, 13384908112032640, 3, 5, 17, 3, 397, 11699487027152015, 3, 7, 13, 3, 17538253145500062, 5, 3, 11821386830082006, 7, 3, 5, 11, 3, 17, 5934367922652338, 3, 11390447802941558, 5674878373964352, 3, 5260157520136739]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33554 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33554 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 268433≤d) (hi : d<268945) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33554+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
