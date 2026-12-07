import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [461, 3, 5, 11570455364729383, 3, 7, 29, 3, 3375955877465276, 8238248033476297, 3, 43, 5, 3, 23, 10364484369916830, 3, 5, 13, 3, 7485492834460745, 11, 3, 3560894515870219, 73, 3, 7, 5, 3, 193, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29331 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29331 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 234649≤d) (hi : d<234905) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29331+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
