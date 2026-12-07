import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 6829630100609679, 5, 3, 7, 103, 3, 5, 9983812284917640, 3, 31, 7, 3, 1714407890232822, 2662549648964364, 3, 19, 5, 3, 10740711930955191, 37, 3, 5, 3196318112118704, 3, 7, 23, 3, 17, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30675 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30675 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 245401≤d) (hi : d<245657) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30675+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
