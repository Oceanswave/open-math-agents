import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 17, 65835861956949252, 3, 577, 66037281110599466, 3, 13, 5, 3, 107, 19, 3, 5, 11, 3, 421, 48977917827315592, 3, 52010866748281918, 7, 3, 43, 5, 3, 11, 23, 3, 5, 461, 3, 63315994248572543, 12093837232513515, 3, 7, 17, 3, 67, 5, 3, 78508782797031574, 7, 3, 5, 41, 3, 13, 11, 3, 19, 29, 3, 17, 5, 3, 7, 63682991469337463, 3, 5, 13, 3, 97, 7, 3, 37, 43, 3, 83146264654046473, 5, 3, 47, 28491535445158994, 3, 5, 26875753369859033, 3, 7, 191, 3, 29, 11, 3, 92048228570074489, 5, 3, 13, 17, 3, 5, 4520989393975409, 3, 11, 46484778890393171, 3, 53, 23, 3, 7, 5, 3, 307, 37, 3, 5, 7, 3, 19, 67991806477452810, 3, 44739600900498241, 11895463755756217, 3, 55401349768019866, 5, 3, 53920670603975722, 74507272079924377, 3, 5, 39933739790574857, 3, 23109483421068182, 73698530058707028, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58342 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58342 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 466737≤d) (hi : d<467761) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58342+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
