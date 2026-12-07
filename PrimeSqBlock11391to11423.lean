import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11391 : List ℕ := [17, 7, 3, 5, 23, 3, 1641192251327954, 11, 3, 179, 3066683398849330, 3, 43, 5, 3, 7, 229, 3, 5, 1701254692162251, 3, 2452288193528698, 7, 3, 3698121169944832, 2853305144507391, 3, 13, 5, 3, 41, 127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11391 : primeBand 11391 values11391=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11391 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 182257≤p) (hi : p<182769) : SquareGoal p := by
  apply primeBand_sound audit11391 pr mod (by omega)
  change p/16<11391+32
  omega
end PowerfulEuclid.Cube.Primitive
