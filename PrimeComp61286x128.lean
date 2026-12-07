import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [229, 17, 3, 1448773471098545, 13, 3, 23, 5, 3, 29, 11, 3, 5, 236442758532776, 3, 19, 68126221715990274, 3, 17, 7, 3, 11, 5, 3, 7026070539277144, 571, 3, 5, 31, 3, 13, 44294406345969362, 3, 7, 19, 3, 68442946886373772, 5, 3, 127, 7, 3, 5, 11, 3, 419, 37, 3, 43, 71, 3, 95928067902156981, 5, 3, 7, 41, 3, 5, 359, 3, 93834030171299125, 7, 3, 163, 173, 3, 467, 5, 3, 13, 103115443587642655, 3, 5, 331, 3, 7, 11, 3, 83354856906450105, 67973078226782783, 3, 71574543791690994, 5, 3, 101, 15397364806205003, 3, 5, 65969314871518072, 3, 31, 19, 3, 317, 92196359015813734, 3, 7, 5, 3, 62571889686965263, 397, 3, 5, 7, 3, 77095427659020040, 75037169272713620, 3, 13, 11, 3, 67, 5, 3, 14035916225337821, 409, 3, 5, 61, 3, 11, 13, 3, 17283405307270056, 7, 3, 6440357973528108, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61286 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 490289≤d) (hi : d<491313) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61286+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
