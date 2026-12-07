import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 41293732375278811, 11, 3, 43, 5, 3, 229, 13, 3, 5, 18542967649006063, 3, 7, 71, 3, 509, 67048054370099313, 3, 67545376305265920, 5, 3, 14587281530041465, 41, 3, 5, 54491863687061316, 3, 457, 521, 3, 29, 101, 3, 7, 5, 3, 66191764790530859, 71526177333517027, 3, 5, 7, 3, 22820537293359758, 31, 3, 11, 13, 3, 52767917460750807, 5, 3, 421, 59, 3, 5, 81476361045112539, 3, 23, 53, 3, 62973418229878804, 7, 3, 17, 5, 3, 277, 11, 3, 5, 73, 3, 13, 283, 3, 7, 79454271746307833, 3, 11, 5, 3, 73564897019798462, 7, 3, 5, 13, 3, 72206932827057394, 29, 3, 197, 66622203805997107, 3, 47, 5, 3, 7, 17, 3, 5, 11, 3, 19, 7, 3, 31, 83, 3, 57927531555201665, 5, 3, 11, 239, 3, 5, 81412653122438992, 3, 7, 63362502200526158, 3, 57817551710696759, 19, 3, 84665692996350138, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55782 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55782 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 446257≤d) (hi : d<447281) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55782+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
