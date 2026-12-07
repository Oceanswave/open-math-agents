import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 43, 3, 5, 23921397292321044, 3, 23, 79, 3, 151, 7, 3, 18738395345830885, 5, 3, 4257142483260518, 4218833435625667, 3, 5, 17, 3, 4920366938168307, 67, 3, 7, 11, 3, 19, 5, 3, 19821208969286948, 7, 3, 5, 18990795225126230, 3, 11, 23175388233384426, 3, 13, 71, 3, 139, 5, 3, 7, 19, 3, 5, 199, 3, 109, 7, 3, 37, 24947378085787912, 3, 4723534255489477, 5, 3, 271, 73, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38930 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38930 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 311441≤d) (hi : d<311953) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38930+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
