import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values15188 : List ℕ := [3, 5, 23, 3, 10572520256265174, 7, 3, 3056128959483163, 12645641689275161, 3, 241, 5, 3, 13, 13966566181232572, 3, 5, 29, 3, 7, 61, 3, 397, 199, 3, 19, 5, 3, 17, 13996230742885919, 3, 5, 4873078050186067, 3, 5821090992092323, 373, 3, 47, 11, 3, 7, 5, 3, 379, 19, 3, 5, 7, 3, 11, 4373381145852828, 3, 13, 9194545396927097, 3, 10854779709408622, 5, 3, 83, 5678070912303157, 3, 5, 17, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit15188 : primeBand 15188 values15188=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom15188 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 243009≤p) (hi : p<244033) : SquareGoal p := by
  apply primeBand_sound audit15188 pr mod (by omega)
  change p/16<15188+64
  omega
end PowerfulEuclid.Cube.Primitive
