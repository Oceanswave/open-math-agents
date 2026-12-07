import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11487 : List ℕ := [23, 5795458259471860, 3, 7, 53, 3, 17, 5, 3, 13, 7, 3, 5, 37, 3, 73, 41, 3, 3460430451386156, 227, 3, 11, 5, 3, 7, 47, 3, 5, 3163230372512049, 3, 961108750943490, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11487 : primeBand 11487 values11487=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11487 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 183793≤p) (hi : p<184305) : SquareGoal p := by
  apply primeBand_sound audit11487 pr mod (by omega)
  change p/16<11487+32
  omega
end PowerfulEuclid.Cube.Primitive
