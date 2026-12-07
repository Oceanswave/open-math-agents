import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10815 : List ℕ := [11, 61, 3, 7, 5, 3, 1001590974424257, 347, 3, 5, 7, 3, 107, 2585175700378484, 3, 17, 941824928725321, 3, 13, 5, 3, 281, 11, 3, 5, 251, 3, 1600888377192426, 19, 3, 73, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10815 : primeBand 10815 values10815=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10815 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 173041≤p) (hi : p<173553) : SquareGoal p := by
  apply primeBand_sound audit10815 pr mod (by omega)
  change p/16<10815+32
  omega
end PowerfulEuclid.Cube.Primitive
