import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10111 : List ℕ := [7, 3, 43, 5, 3, 17, 44431937692111, 3, 5, 130490900657266, 3, 11, 4179746891681485, 3, 7, 3037312323779382, 3, 347, 5, 3, 13, 7, 3, 5, 31, 3, 241, 1105402749181290, 3, 19, 1243562975238651, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10111 : primeBand 10111 values10111=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10111 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 161777≤p) (hi : p<162289) : SquareGoal p := by
  apply primeBand_sound audit10111 pr mod (by omega)
  change p/16<10111+32
  omega
end PowerfulEuclid.Cube.Primitive
