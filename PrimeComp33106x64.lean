import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 29, 5, 3, 12746973717323133, 17519928390324510, 3, 5, 11, 3, 7, 23, 3, 13, 4519786352066665, 3, 4502973840172830, 5, 3, 11, 43, 3, 5, 47, 3, 127, 13, 3, 139, 17, 3, 7, 5, 3, 23, 12867485522398246, 3, 5, 7, 3, 2227909450673899, 11, 3, 10926443451805060, 163, 3, 17, 5, 3, 12060285710042083, 10375222617815395, 3, 5, 10198265468891659, 3, 61, 19, 3, 12083698180785733, 7, 3, 16291417092742938, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33106 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33106 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 264849≤d) (hi : d<265361) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33106+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
