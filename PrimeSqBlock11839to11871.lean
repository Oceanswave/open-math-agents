import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11839 : List ℕ := [5, 3, 29, 717030231060725, 3, 5, 79, 3, 7, 163, 3, 17, 1116679588414655, 3, 61, 5, 3, 2369015376326750, 4752157466943298, 3, 5, 11, 3, 53, 347, 3, 229, 373, 3, 7, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11839 : primeBand 11839 values11839=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11839 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 189425≤p) (hi : p<189937) : SquareGoal p := by
  apply primeBand_sound audit11839 pr mod (by omega)
  change p/16<11839+32
  omega
end PowerfulEuclid.Cube.Primitive
