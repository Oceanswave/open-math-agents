import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9951 : List ℕ := [113, 3657879829462554, 3, 5, 149, 3, 7, 283, 3, 500604727033322, 47, 3, 17, 5, 3, 996580238615601, 671102008128051, 3, 5, 3149746087319114, 3, 2948078774570498, 3761840536522352, 3, 13, 802180196745543, 3, 7, 5, 3, 4035739401101369, 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9951 : primeBand 9951 values9951=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9951 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 159217≤p) (hi : p<159729) : SquareGoal p := by
  apply primeBand_sound audit9951 pr mod (by omega)
  change p/16<9951+32
  omega
end PowerfulEuclid.Cube.Primitive
