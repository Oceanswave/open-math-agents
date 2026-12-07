import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 87859842934624037, 27793797266037791, 3, 181, 5, 3, 43, 29, 3, 5, 11, 3, 13, 41, 3, 53, 7, 3, 19, 5, 3, 11, 541, 3, 5, 13, 3, 313, 251, 3, 7, 56214153616688481, 3, 59, 5, 3, 29, 7, 3, 5, 87042581361087800, 3, 71, 11, 3, 409, 17, 3, 11349758360166779, 5, 3, 7, 167, 3, 5, 23, 3, 3962906975102341, 7, 3, 12346502459079972, 3420275218617710, 3, 17, 5, 3, 367, 31, 3, 5, 43949848538560086, 3, 7, 47, 3, 19, 11, 3, 23, 5, 3, 269, 21126113427078147, 3, 5, 35766488987242182, 3, 11, 277, 3, 13, 191, 3, 7, 5, 3, 239, 17, 3, 5, 7, 3, 31793818883652709, 13, 3, 89662485531266592, 58691226651582917, 3, 157, 5, 3, 24664372190899046, 21215315719500959, 3, 5, 227, 3, 8484687405060069, 523, 3, 11, 7, 3, 29, 5, 3, 4497472928456859]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56038 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56038 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 448305≤d) (hi : d<449329) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56038+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
