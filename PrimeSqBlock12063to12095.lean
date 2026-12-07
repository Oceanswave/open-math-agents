import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12063 : List ℕ := [4701151640404782, 5, 3, 548975052241644, 5311060294926918, 3, 5, 313, 3, 4641987867458136, 29, 3, 1619782383607323, 47, 3, 7, 5, 3, 13, 79, 3, 5, 7, 3, 5893416279665592, 17, 3, 6501079770868382, 11, 3, 181, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12063 : primeBand 12063 values12063=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12063 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 193009≤p) (hi : p<193521) : SquareGoal p := by
  apply primeBand_sound audit12063 pr mod (by omega)
  change p/16<12063+32
  omega
end PowerfulEuclid.Cube.Primitive
