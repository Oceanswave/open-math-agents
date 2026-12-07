import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 23, 179, 3, 7, 5, 3, 11, 7922529827904269, 3, 5, 7, 3, 83, 17, 3, 557, 409, 3, 43, 5, 3, 82523561719387365, 523, 3, 5, 19, 3, 193, 11, 3, 17, 7, 3, 139, 5, 3, 67462762759957738, 13, 3, 5, 61, 3, 587, 62104853787466621, 3, 7, 23, 3, 73, 5, 3, 50210544528033869, 7, 3, 5, 73740750831269193, 3, 167, 92416200898601979, 3, 68009987716701820, 11, 3, 13, 5, 3, 7, 601, 3, 5, 41, 3, 11, 7, 3, 67, 13, 3, 503, 5, 3, 17, 19, 3, 5, 277, 3, 7, 49789532373541361, 3, 401, 84648477340854538, 3, 64211191272943437, 5, 3, 13195578865207641, 94604264630426538, 3, 5, 47, 3, 13, 311, 3, 11, 23839376389101520, 3, 7, 5, 3, 29, 36312188377669564, 3, 5, 7, 3, 4297571248529780, 37578094082621561, 3, 19, 73, 3, 263, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57702 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57702 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 461617≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57702+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
