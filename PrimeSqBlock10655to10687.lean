import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10655 : List ℕ := [3, 4302701624981388, 7, 3, 5, 17, 3, 31, 1290952961783233, 3, 4080613912477746, 47, 3, 322717062076016, 5, 3, 7, 11, 3, 5, 239202407873009, 3, 13, 7, 3, 2903466299223026, 29, 3, 11, 5, 3, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10655 : primeBand 10655 values10655=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10655 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 170481≤p) (hi : p<170993) : SquareGoal p := by
  apply primeBand_sound audit10655 pr mod (by omega)
  change p/16<10655+32
  omega
end PowerfulEuclid.Cube.Primitive
