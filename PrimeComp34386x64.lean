import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [239, 3, 5, 103, 3, 11729862151814876, 73, 3, 8814259379543667, 6050980706169753, 3, 7, 5, 3, 8245585786790039, 11, 3, 5, 7, 3, 13, 409, 3, 151, 17, 3, 11, 5, 3, 6751414298653084, 19, 3, 5, 13, 3, 509, 383, 3, 5105456388634011, 7, 3, 17, 5, 3, 53, 157546466537161, 3, 5, 11, 3, 11986288307691366, 31, 3, 7, 8685731815346317, 3, 61, 5, 3, 11, 7, 3, 5, 17476037377673164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34386 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34386 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 275089≤d) (hi : d<275601) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34386+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
