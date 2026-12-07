import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15508 : List ℕ := [7, 3, 6305268517248689, 1529749906748917, 3, 13, 5, 3, 1573824750217506, 19, 3, 5, 239, 3, 7, 11, 3, 8742141624435861, 13, 3, 59, 5, 3, 43, 181, 3, 5, 23, 3, 7245110932222520, 11121737714028429, 3, 11749409090047630, 13212040211735172, 3, 7, 5, 3, 7569531187883688, 3331286401957676, 3, 5, 7, 3, 13, 29, 3, 19, 11, 3, 23, 5, 3, 307, 41, 3, 5, 13, 3, 11, 15079360599059305, 3, 37, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15508 : primeBand 15508 values15508=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15508 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 248129≤p) (hi : p<249153) : SquareGoal p := by
  apply primeBand_sound audit15508 pr mod (by omega)
  change p/16<15508+64
  omega
end PowerfulEuclid.Cube.Primitive
