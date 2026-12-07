import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16969 : List ℕ := [5, 3, 7, 16504289547902795, 3, 5, 11, 3, 61, 7, 3, 19, 97, 3, 13402017915125865, 5, 3, 11, 191, 3, 5, 17179463201597907, 3, 7, 43, 3, 13, 193, 3, 4854195864120244, 5, 3, 17, 199, 3, 5, 157, 3, 23, 11, 3, 127, 47, 3, 7, 5, 3, 1808509293694314, 31, 3, 5, 7, 3, 14727267468276587, 6645375621992307, 3, 211, 15855839679654635, 3, 2829881459912979, 5, 3, 269, 29, 3, 5, 17, 3, 19, 41, 3, 103, 7, 3, 389, 5, 3, 1684917748982072, 13, 3, 5, 37, 3, 11, 23, 3, 7, 19, 3, 47, 5, 3, 29, 7, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16969 : primeBand 16969 values16969=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16969 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 271505≤p) (hi : p<273041) : SquareGoal p := by
  apply primeBand_sound audit16969 pr mod (by omega)
  change p/16<16969+96
  omega
end PowerfulEuclid.Cube.Primitive
