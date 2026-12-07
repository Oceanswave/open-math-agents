import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17161 : List ℕ := [37, 3, 17388610370589670, 5, 3, 457, 7, 3, 5, 19, 3, 31, 11, 3, 97, 3102050143035650, 3, 191, 5, 3, 7, 421, 3, 5, 1858296731643737, 3, 11925896281569002, 7, 3, 13, 23, 3, 239, 5, 3, 73, 8814259379543667, 3, 5, 8245585786790039, 3, 7, 13, 3, 17, 11, 3, 19, 5, 3, 383, 5105456388634011, 3, 5, 53, 3, 11, 11986288307691366, 3, 8685731815346317, 61, 3, 7, 5, 3, 367, 19, 3, 5, 7, 3, 293, 6242966102391697, 3, 29, 211, 3, 83, 5, 3, 311, 13, 3, 5, 7006977371304738, 3, 107, 12693330918448971, 3, 11, 7, 3, 19009431912619076, 5, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17161 : primeBand 17161 values17161=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17161 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 274577≤p) (hi : p<276113) : SquareGoal p := by
  apply primeBand_sound audit17161 pr mod (by omega)
  change p/16<17161+96
  omega
end PowerfulEuclid.Cube.Primitive
