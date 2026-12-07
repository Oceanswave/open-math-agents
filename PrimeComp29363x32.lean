import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 29, 239, 3, 47, 12009346348864392, 3, 6000154024151202, 5, 3, 13, 4678018321247293, 3, 5, 61, 3, 19, 11652865822717291, 3, 31, 7, 3, 233, 5, 3, 191, 23, 3, 5, 113]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29363 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29363 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 234905≤d) (hi : d<235161) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29363+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
