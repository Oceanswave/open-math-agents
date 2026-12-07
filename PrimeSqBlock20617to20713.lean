import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20617 : List ℕ := [8527260395631994, 3, 5, 359, 3, 13, 24451392665959664, 3, 7, 29456588496756147, 3, 19, 5, 3, 29793439766541776, 7, 3, 5, 13, 3, 61, 11, 3, 1433260584974645, 23, 3, 13375535722959961, 5, 3, 7, 19, 3, 5, 163, 3, 26735031189207114, 7, 3, 563, 17, 3, 383, 5, 3, 13, 311, 3, 5, 28787012788728906, 3, 7, 30268631760430564, 3, 29367405029199271, 11, 3, 17, 5, 3, 37, 47, 3, 5, 409, 3, 11, 149, 3, 19, 29, 3, 7, 5, 3, 43, 71, 3, 5, 7, 3, 30405950232424986, 61, 3, 13, 8554445556214280, 3, 17075120546356746, 5, 3, 31, 17, 3, 5, 23, 3, 283]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20617 : primeBand 20617 values20617=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20617 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 329873≤p) (hi : p<331409) : SquareGoal p := by
  apply primeBand_sound audit20617 pr mod (by omega)
  change p/16<20617+96
  omega
end PowerfulEuclid.Cube.Primitive
