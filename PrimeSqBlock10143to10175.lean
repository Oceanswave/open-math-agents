import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10143 : List ℕ := [1572268758334326, 5, 3, 7, 179, 3, 5, 17, 3, 127, 7, 3, 11, 43, 3, 1926458413958663, 5, 3, 3316086467828794, 880781994118487, 3, 5, 2176428529206609, 3, 7, 37, 3, 13, 109, 3, 139, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10143 : primeBand 10143 values10143=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10143 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 162289≤p) (hi : p<162801) : SquareGoal p := by
  apply primeBand_sound audit10143 pr mod (by omega)
  change p/16<10143+32
  omega
end PowerfulEuclid.Cube.Primitive
