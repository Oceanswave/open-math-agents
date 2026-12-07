import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 139, 36640279207985082, 3, 5, 83284729210546227, 3, 17, 89, 3, 7, 19, 3, 337, 5, 3, 43, 7, 3, 5, 97, 3, 77966250840258827, 631, 3, 79, 193, 3, 11, 5, 3, 7, 13, 3, 5, 463, 3, 40182118089989391, 7, 3, 23, 17, 3, 69244455661459208, 5, 3, 41675098024621194, 87590873431242588, 3, 5, 11, 3, 7, 43394952221761658, 3, 67963419008682024, 521, 3, 13, 5, 3, 11, 47, 3, 5, 83, 3, 41399976783456334, 19, 3, 10541294768508597, 13, 3, 7, 5, 3, 359, 15384487573237703, 3, 5, 7, 3, 85973255153727167, 11, 3, 35179643954497263, 23, 3, 76504726011668620, 5, 3, 37, 17, 3, 5, 86620346843353642, 3, 13, 3082089432896448, 3, 2465000082319442, 7, 3, 41509905827232292, 5, 3, 19, 389, 3, 5, 13, 3, 101, 53, 3, 7, 11, 3, 163, 5, 3, 10378894740596028, 7, 3, 5, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57318 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57318 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 458545≤d) (hi : d<459569) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57318+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
