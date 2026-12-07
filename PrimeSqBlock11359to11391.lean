import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11359 : List ℕ := [5, 3, 4809096302905417, 107, 3, 5, 11, 3, 1726898329505036, 2109764570617159, 3, 109, 7, 3, 283, 5, 3, 11, 29, 3, 5, 41, 3, 269, 1094298318819167, 3, 7, 6044872714358393, 3, 256359782999504, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11359 : primeBand 11359 values11359=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11359 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 181745≤p) (hi : p<182257) : SquareGoal p := by
  apply primeBand_sound audit11359 pr mod (by omega)
  change p/16<11359+32
  omega
end PowerfulEuclid.Cube.Primitive
