import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [283, 3, 13, 3056128959483163, 3, 12645641689275161, 5, 3, 13122163030621740, 241, 3, 5, 157, 3, 1772303188060784, 13, 3, 13966566181232572, 79, 3, 7, 5, 3, 29, 113, 3, 5, 7, 3, 61, 43, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30387 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30387 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 243097≤d) (hi : d<243353) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30387+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
