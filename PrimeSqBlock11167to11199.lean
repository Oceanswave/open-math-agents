import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11167 : List ℕ := [11, 3, 5, 17, 3, 4673167323141540, 53, 3, 7, 1671266546514719, 3, 11, 5, 3, 1569602948547775, 7, 3, 5, 19, 3, 17, 23, 3, 4901277212846284, 2336921894442005, 3, 4298153017928820, 5, 3, 7, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11167 : primeBand 11167 values11167=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11167 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 178673≤p) (hi : p<179185) : SquareGoal p := by
  apply primeBand_sound audit11167 pr mod (by omega)
  change p/16<11167+32
  omega
end PowerfulEuclid.Cube.Primitive
