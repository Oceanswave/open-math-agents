import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 3204625290833369, 3, 11, 137, 3, 5522325765551422, 5762315774157746, 3, 154496061250918, 5, 3, 7, 1643744196125170, 3, 5, 9619880212284918, 3, 31, 7, 3, 41, 139, 3, 199, 5, 3, 17, 7925180547946500, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27411 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27411 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 219289≤d) (hi : d<219545) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27411+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
