import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values17353 : List ℕ := [101, 3, 71, 7, 3, 17, 5, 3, 229, 6383894021229042, 3, 5, 109, 3, 241, 5738757170576260, 3, 7, 11, 3, 233, 5, 3, 3791971787032113, 7, 3, 5, 29, 3, 11, 37, 3, 13, 12022290154280828, 3, 13068300025425639, 5, 3, 7, 17, 3, 5, 20922667942172271, 3, 21511270951887165, 7, 3, 199, 139, 3, 307, 5, 3, 10712246573615571, 41, 3, 5, 19468939253314598, 3, 7, 19386612403427766, 3, 11, 59, 3, 7037722674795041, 5, 3, 23, 5190652713335294, 3, 5, 13222305528772177, 3, 53, 9051649741062506, 3, 13472058247592104, 151, 3, 7, 5, 3, 19, 11, 3, 5, 7, 3, 15819699944033123, 17, 3, 2636519824046858, 7277922060407406, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit17353 : primeBand 17353 values17353=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom17353 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 277649≤p) (hi : p<279185) : SquareGoal p := by
  apply primeBand_sound audit17353 pr mod (by omega)
  change p/16<17353+96
  omega
end PowerfulEuclid.Cube.Primitive
