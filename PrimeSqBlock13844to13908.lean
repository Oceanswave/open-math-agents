import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13844 : List ℕ := [3, 19, 48739044585064, 3, 67, 5, 3, 11, 251, 3, 5, 31, 3, 2202457794204151, 226002781016305, 3, 211, 463, 3, 7, 5, 3, 61, 5633939935762014, 3, 5, 7, 3, 6816704220856856, 11, 3, 13, 53, 3, 233, 5, 3, 41, 6880956898449327, 3, 5, 2286689607156371, 3, 8730774512948306, 13, 3, 17, 7, 3, 7624977669802527, 5, 3, 8314679989018771, 43, 3, 5, 29, 3, 19, 181, 3, 7, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13844 : primeBand 13844 values13844=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13844 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 221505≤p) (hi : p<222529) : SquareGoal p := by
  apply primeBand_sound audit13844 pr mod (by omega)
  change p/16<13844+64
  omega
end PowerfulEuclid.Cube.Primitive
