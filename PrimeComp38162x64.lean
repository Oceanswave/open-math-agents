import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5031211906652391, 5, 3, 503, 489155611691726, 3, 5, 10420117978101980, 3, 20832660762142598, 9871399896410447, 3, 11, 7343009502734826, 3, 7, 5, 3, 5890752143367406, 20930723799130353, 3, 5, 7, 3, 7350219814279817, 1171366943479325, 3, 13, 25301796900997521, 3, 89, 5, 3, 59, 11, 3, 5, 9583498610766356, 3, 17, 13, 3, 18317244612596154, 7, 3, 11, 5, 3, 239, 29, 3, 5, 311, 3, 19, 41, 3, 7, 18990562267985276, 3, 167, 5, 3, 313]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38162 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38162 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 305297≤d) (hi : d<305809) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38162+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
