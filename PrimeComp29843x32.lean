import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 257, 3, 113, 7, 3, 31, 6807834562292562, 3, 79, 5, 3, 3574183190156812, 13, 3, 5, 29, 3, 7, 4129734049823161, 3, 173, 11611902928566856, 3, 61, 5, 3, 197, 17, 3, 5, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29843 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29843 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 238745≤d) (hi : d<239001) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29843+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
