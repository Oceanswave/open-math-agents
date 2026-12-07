import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10079 : List ℕ := [3, 1549080450493194, 101, 3, 7, 5, 3, 4109767704652384, 251, 3, 5, 7, 3, 13, 167, 3, 2778843149050184, 67, 3, 86842780353679, 5, 3, 29, 19, 3, 5, 13, 3, 23, 2191355607937310, 3, 807651027161106]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10079 : primeBand 10079 values10079=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10079 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 161265≤p) (hi : p<161777) : SquareGoal p := by
  apply primeBand_sound audit10079 pr mod (by omega)
  change p/16<10079+32
  omega
end PowerfulEuclid.Cube.Primitive
