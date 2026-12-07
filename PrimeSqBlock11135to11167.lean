import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11135 : List ℕ := [3, 17, 73, 3, 5, 7, 3, 23, 884503108617066, 3, 11, 139, 3, 107, 5, 3, 1298667438544465, 109, 3, 5, 3846522402321313, 3, 3506835383486301, 13, 3, 2052376933697652, 7, 3, 4980936175451586, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11135 : primeBand 11135 values11135=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11135 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 178161≤p) (hi : p<178673) : SquareGoal p := by
  apply primeBand_sound audit11135 pr mod (by omega)
  change p/16<11135+32
  omega
end PowerfulEuclid.Cube.Primitive
