import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9759 : List ℕ := [5, 19, 3, 23, 31, 3, 163569489207616, 3748754097684717, 3, 7, 5, 3, 127, 3815724370552059, 3, 5, 7, 3, 311, 101, 3, 13, 11, 3, 157, 5, 3, 97284235562257, 3206626647323629, 3, 5, 1562484899431590]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9759 : primeBand 9759 values9759=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9759 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 156145≤p) (hi : p<156657) : SquareGoal p := by
  apply primeBand_sound audit9759 pr mod (by omega)
  change p/16<9759+32
  omega
end PowerfulEuclid.Cube.Primitive
