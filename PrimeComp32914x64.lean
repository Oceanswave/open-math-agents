import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 11, 3, 5, 389, 3, 17013698803346878, 67, 3, 13, 4504883554111796, 3, 7, 5, 3, 131, 17, 3, 5, 7, 3, 17301692575272015, 13, 3, 13756292089588873, 15757970491022280, 3, 13863916563413520, 5, 3, 4448941630873314, 53, 3, 5, 11, 3, 4077081877505758, 239, 3, 43, 7, 3, 6486134482468247, 5, 3, 11, 457, 3, 5, 307, 3, 3199580173332136, 13050679195688958, 3, 7, 5777655202053530, 3, 19, 5, 3, 251, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32914 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32914 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 263313≤d) (hi : d<263825) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32914+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
