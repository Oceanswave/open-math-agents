import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18889 : List ℕ := [5, 3, 47, 10127647276806369, 3, 5, 149, 3, 191, 83, 3, 11, 13514695406602122, 3, 7, 5, 3, 13, 18043912155722678, 3, 5, 7, 3, 13451852771649602, 18444626081739009, 3, 127, 23, 3, 19, 5, 3, 97, 11, 3, 5, 6926228603436651, 3, 20126575942789153, 43, 3, 139, 7, 3, 11, 5, 3, 6361888852190109, 19, 3, 5, 67, 3, 13542251163464281, 19065616217034931, 3, 7, 29, 3, 73, 5, 3, 21522717791490553, 7, 3, 5, 11, 3, 7380554501266674, 13, 3, 5157054720790671, 9759685789717082, 3, 6237918593162563, 5, 3, 7, 14525713664162910, 3, 5, 31, 3, 20316417460444078, 7, 3, 19, 4718203414033580, 3, 27044804327043785, 5, 3, 83, 13684668676339894, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18889 : primeBand 18889 values18889=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18889 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 302225≤p) (hi : p<303761) : SquareGoal p := by
  apply primeBand_sound audit18889 pr mod (by omega)
  change p/16<18889+96
  omega
end PowerfulEuclid.Cube.Primitive
