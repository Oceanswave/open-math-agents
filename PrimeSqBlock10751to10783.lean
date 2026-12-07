import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10751 : List ℕ := [3, 71, 2789982614956217, 3, 7, 1342938337332558, 3, 43, 5, 3, 167, 7, 3, 5, 41, 3, 19, 13, 3, 3500216298196741, 11, 3, 97, 5, 3, 7, 3991700580992429, 3, 5, 173, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10751 : primeBand 10751 values10751=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10751 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 172017≤p) (hi : p<172529) : SquareGoal p := by
  apply primeBand_sound audit10751 pr mod (by omega)
  change p/16<10751+32
  omega
end PowerfulEuclid.Cube.Primitive
