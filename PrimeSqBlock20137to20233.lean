import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20137 : List ℕ := [21028534358563763, 3, 5, 79, 3, 7, 11, 3, 157, 17, 3, 31, 5, 3, 28920795531030475, 31788169676249217, 3, 5, 389, 3, 15708071459786537, 23, 3, 47, 163, 3, 7, 5, 3, 307, 13, 3, 5, 7, 3, 19, 11080379404657650, 3, 43, 11, 3, 807341679987141, 5, 3, 23, 97, 3, 5, 127, 3, 11, 22703617776200241, 3, 211, 7, 3, 13, 5, 3, 10081511583811199, 17, 3, 5, 6614603389716124, 3, 18599722089256908, 2742594371576851, 3, 7, 13, 3, 313, 5, 3, 19820433650045279, 7, 3, 5, 10853625118399752, 3, 23487638438759676, 43, 3, 11, 21670047898064211, 3, 491, 5, 3, 7, 23, 3, 5, 431, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20137 : primeBand 20137 values20137=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20137 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 322193≤p) (hi : p<323729) : SquareGoal p := by
  apply primeBand_sound audit20137 pr mod (by omega)
  change p/16<20137+96
  omega
end PowerfulEuclid.Cube.Primitive
