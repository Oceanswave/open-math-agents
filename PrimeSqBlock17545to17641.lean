import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17545 : List ℕ := [7, 3, 11, 11093655569849363, 3, 19, 7336296514946083, 3, 163, 5, 3, 15721017539735901, 17180552959603351, 3, 5, 191, 3, 17, 97, 3, 463, 7, 3, 37, 5, 3, 41, 4986267435405163, 3, 5, 31, 3, 13422602075583517, 17150860431162616, 3, 7, 5327004828574547, 3, 29, 5, 3, 53, 7, 3, 5, 229, 3, 397, 13, 3, 43, 17, 3, 271, 5, 3, 7, 11, 3, 5, 23, 3, 19, 7, 3, 9812116759659172, 910021669209478, 3, 11, 5, 3, 14528616240167778, 251, 3, 5, 15965921571780847, 3, 7, 457, 3, 7389681852680746, 19, 3, 23, 5, 3, 2599857843659766, 13, 3, 5, 11, 3, 31, 43, 3, 15068873685166753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17545 : primeBand 17545 values17545=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17545 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 280721≤p) (hi : p<282257) : SquareGoal p := by
  apply primeBand_sound audit17545 pr mod (by omega)
  change p/16<17545+96
  omega
end PowerfulEuclid.Cube.Primitive
