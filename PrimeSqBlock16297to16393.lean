import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16297 : List ℕ := [2409928429048232, 3, 5, 41, 3, 97, 12723897613955747, 3, 43, 7, 3, 311, 5, 3, 499, 359, 3, 5, 11, 3, 23, 5667086834685506, 3, 7, 17, 3, 3686016107961106, 5, 3, 11, 7, 3, 5, 2059567772345028, 3, 13, 12727200634688653, 3, 31, 29, 3, 17, 5, 3, 7, 373, 3, 5, 13, 3, 37, 7, 3, 759710882757114, 431, 3, 19, 5, 3, 16941066507452432, 7772699709858207, 3, 5, 3654161732923883, 3, 7, 23, 3, 29, 31, 3, 379, 5, 3, 13, 17, 3, 5, 127, 3, 157, 2718560096383488, 3, 137, 11, 3, 7, 5, 3, 23, 2127504928916302, 3, 5, 7, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16297 : primeBand 16297 values16297=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16297 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 260753≤p) (hi : p<262289) : SquareGoal p := by
  apply primeBand_sound audit16297 pr mod (by omega)
  change p/16<16297+96
  omega
end PowerfulEuclid.Cube.Primitive
