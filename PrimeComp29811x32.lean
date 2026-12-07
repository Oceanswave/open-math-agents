import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [71, 3, 5, 11, 3, 7480266999514115, 13, 3, 7, 17, 3, 227, 5, 3, 11, 7, 3, 5, 127, 3, 9894015745591215, 12457924190360937, 3, 9609675982032419, 7363511344945086, 3, 17, 5, 3, 7, 2115473139342699, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29811 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29811 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 238489≤d) (hi : d<238745) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29811+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
