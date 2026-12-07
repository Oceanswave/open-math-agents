import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 41, 79, 3, 5, 7, 3, 22380673386409652, 47, 3, 157, 11, 3, 13, 5, 3, 19, 21769427390200160, 3, 5, 59, 3, 11, 293, 3, 21370180655053274, 7, 3, 28462658024830154, 5, 3, 13823924051213435, 23570690596498372, 3, 5, 19, 3, 53, 17, 3, 7, 493780718949231, 3, 31, 5, 3, 139, 7, 3, 5, 1796052652120664, 3, 13, 29, 3, 11, 20998564035897921, 3, 26681593619993894, 5, 3, 7, 3843209051544708, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40594 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40594 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 324753≤d) (hi : d<325265) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40594+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
