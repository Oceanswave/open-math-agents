import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19849 : List ℕ := [5, 3, 27596947292810106, 191, 3, 5, 7, 3, 11, 707950062894935, 3, 197, 25927933604403992, 3, 283, 5, 3, 1875104832118891, 41, 3, 5, 3148739085675852, 3, 109, 18046326242452124, 3, 25106018889595867, 7, 3, 47, 5, 3, 13, 23, 3, 5, 22370042013350172, 3, 19, 4008998564674473, 3, 7, 17, 3, 11884820922095612, 5, 3, 28815921100103855, 7, 3, 5, 31, 3, 359, 29, 3, 23, 19, 3, 17, 5, 3, 7, 11, 3, 5, 7124127976925845, 3, 43, 7, 3, 13, 32177471837141283, 3, 11, 5, 3, 3320988628009303, 16666164110447845, 3, 5, 6223992353347943, 3, 7, 13, 3, 467, 37, 3, 149, 5, 3, 18507071441475306, 17, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19849 : primeBand 19849 values19849=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19849 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 317585≤p) (hi : p<319121) : SquareGoal p := by
  apply primeBand_sound audit19849 pr mod (by omega)
  change p/16<19849+96
  omega
end PowerfulEuclid.Cube.Primitive
