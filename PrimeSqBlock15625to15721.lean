import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15625 : List ℕ := [53, 3, 7, 2087619576148250, 3, 13, 19, 3, 11, 5, 3, 101, 79, 3, 5, 29, 3, 107, 13, 3, 193, 59, 3, 7, 5, 3, 71, 7162212388069208, 3, 5, 7, 3, 67, 17, 3, 43, 83, 3, 73, 5, 3, 11, 4096731475842186, 3, 5, 4738579926188641, 3, 1021766668692318, 23, 3, 17, 7, 3, 53, 5, 3, 37, 13, 3, 5, 41, 3, 9492419461878856, 11, 3, 7, 5034344765122551, 3, 257, 5, 3, 23, 7, 3, 5, 3445535306345656, 3, 3742859840253170, 43, 3, 59, 15526103689027507, 3, 13, 5, 3, 7, 15088243094999562, 3, 5, 31, 3, 2294251289098409, 7, 3, 97]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15625 : primeBand 15625 values15625=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15625 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 250001≤p) (hi : p<251537) : SquareGoal p := by
  apply primeBand_sound audit15625 pr mod (by omega)
  change p/16<15625+96
  omega
end PowerfulEuclid.Cube.Primitive
