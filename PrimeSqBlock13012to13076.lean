import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13012 : List ℕ := [61, 3, 5, 11, 3, 13, 31, 3, 41, 8166099806973814, 3, 7, 5, 3, 11, 5734078905148784, 3, 5, 7, 3, 1330072007251402, 6762681804866111, 3, 73, 2382439263208239, 3, 4707041596033795, 5, 3, 7711453734110897, 7849291783186068, 3, 5, 2690872672416351, 3, 19, 11, 3, 59, 7, 3, 457, 5, 3, 13, 17, 3, 5, 4408402704049674, 3, 7476575492173884, 47, 3, 7, 19, 3, 7772097248059555, 5, 3, 283, 7, 3, 5, 2915398570627712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13012 : primeBand 13012 values13012=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13012 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 208193≤p) (hi : p<209217) : SquareGoal p := by
  apply primeBand_sound audit13012 pr mod (by omega)
  change p/16<13012+64
  omega
end PowerfulEuclid.Cube.Primitive
