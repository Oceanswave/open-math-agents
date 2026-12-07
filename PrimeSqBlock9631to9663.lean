import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9631 : List ℕ := [2404144066483318, 3, 79, 5, 3, 53, 13, 3, 5, 17, 3, 7, 277, 3, 2074013491627631, 19, 3, 227171191190883, 5, 3, 3640768346397012, 389, 3, 5, 241, 3, 17, 41, 3, 11, 331, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9631 : primeBand 9631 values9631=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9631 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 154097≤p) (hi : p<154609) : SquareGoal p := by
  apply primeBand_sound audit9631 pr mod (by omega)
  change p/16<9631+32
  omega
end PowerfulEuclid.Cube.Primitive
