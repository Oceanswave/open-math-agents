import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13972 : List ℕ := [11, 3, 5, 7, 3, 8109493935009324, 19, 3, 5816476842230922, 5148556139962549, 3, 11, 5, 3, 109, 29, 3, 5, 3299965690130007, 3, 13, 241, 3, 2539488722841144, 7, 3, 1591184719022434, 5, 3, 83, 4583726419202280, 3, 5, 11, 3, 8286601911446929, 1138514412964608, 3, 7, 9798055193511331, 3, 4269987030227530, 5, 3, 11, 7, 3, 5, 101, 3, 157, 89, 3, 9331511625762869, 17, 3, 3939101142087106, 5, 3, 7, 2540985186447016, 3, 5, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13972 : primeBand 13972 values13972=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13972 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 223553≤p) (hi : p<224577) : SquareGoal p := by
  apply primeBand_sound audit13972 pr mod (by omega)
  change p/16<13972+64
  omega
end PowerfulEuclid.Cube.Primitive
