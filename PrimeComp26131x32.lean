import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 5, 3, 419, 7772097248059555, 3, 5, 79, 3, 163, 283, 3, 7, 37, 3, 29, 5, 3, 2915398570627712, 7, 3, 5, 7745278790466114, 3, 4061794665336050, 4618966950050742, 3, 59, 31, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26131 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26131 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 209049≤d) (hi : d<209305) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26131+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
