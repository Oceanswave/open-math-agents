import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 5, 3, 19, 13, 3, 5, 7, 3, 30368491562579587, 17968456720175484, 3, 37, 11, 3, 61, 5, 3, 23, 67, 3, 5, 19, 3, 11, 10780582197332444, 3, 179, 7, 3, 13, 5, 3, 83, 79, 3, 5, 31, 3, 11207469289199802, 12700246067185705, 3, 7, 13, 3, 367, 5, 3, 239, 7, 3, 5, 4424903259785422, 3, 173, 137, 3, 11, 17, 3, 19, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41746 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41746 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 333969≤d) (hi : d<334481) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41746+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
