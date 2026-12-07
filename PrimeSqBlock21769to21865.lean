import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21769 : List ℕ := [5, 3, 11, 14378913679376336, 3, 5, 8907473492954243, 3, 1576139928160518, 17, 3, 7, 563, 3, 167, 5, 3, 37, 7, 3, 5, 443, 3, 13, 11, 3, 17, 61, 3, 33137307776602197, 5, 3, 7, 32869833007652963, 3, 5, 13, 3, 383, 7, 3, 151, 461, 3, 421, 5, 3, 113, 29, 3, 5, 27216483292420489, 3, 7, 37, 3, 19, 11, 3, 71, 5, 3, 13, 21224899732153400, 3, 5, 41, 3, 11, 12412258246982745, 3, 223, 59, 3, 7, 5, 3, 17, 9388902704658178, 3, 5, 7, 3, 43, 31, 3, 89, 6637371047188091, 3, 10798648450677875, 5, 3, 257, 11486328578899885, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21769 : primeBand 21769 values21769=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21769 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 348305≤p) (hi : p<349841) : SquareGoal p := by
  apply primeBand_sound audit21769 pr mod (by omega)
  change p/16<21769+96
  omega
end PowerfulEuclid.Cube.Primitive
