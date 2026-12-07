import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 311, 3, 179, 19, 3, 239, 11, 3, 181, 5, 3, 7, 6187157099835324, 3, 5, 47, 3, 11, 7, 3, 79, 11736665202750436, 3, 13, 5, 3, 41, 11089710481405319, 3, 5, 227]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28883 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28883 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 231065≤d) (hi : d<231321) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28883+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
