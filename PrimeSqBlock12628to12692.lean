import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12628 : List ℕ := [1217850399047255, 3, 11, 7, 3, 3214947844891259, 5, 3, 181, 23, 3, 5, 13, 3, 67, 5969455490399007, 3, 7, 31, 3, 19, 5, 3, 41, 7, 3, 5, 1184853169629224, 3, 53, 63451482430284, 3, 23, 7650814876660178, 3, 11, 5, 3, 7, 19, 3, 5, 73, 3, 5916642690477046, 7, 3, 139, 7369890839280165, 3, 109, 5, 3, 137, 29, 3, 5, 11, 3, 7, 89, 3, 277, 4259587387821789]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12628 : primeBand 12628 values12628=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12628 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 202049≤p) (hi : p<203073) : SquareGoal p := by
  apply primeBand_sound audit12628 pr mod (by omega)
  change p/16<12628+64
  omega
end PowerfulEuclid.Cube.Primitive
