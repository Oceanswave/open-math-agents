import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10719 : List ℕ := [5, 7, 3, 1184739982339986, 37, 3, 157, 4021366807681083, 3, 17, 5, 3, 2960577020055913, 3623768374742082, 3, 5, 3815697255434019, 3, 4359998038410873, 11, 3, 239, 7, 3, 1973653566383814, 5, 3, 3824653366402082, 373, 3, 5, 3689455543719725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10719 : primeBand 10719 values10719=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10719 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 171505≤p) (hi : p<172017) : SquareGoal p := by
  apply primeBand_sound audit10719 pr mod (by omega)
  change p/16<10719+32
  omega
end PowerfulEuclid.Cube.Primitive
