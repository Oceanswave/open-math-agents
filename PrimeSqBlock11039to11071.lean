import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11039 : List ℕ := [3, 1400646348782239, 13, 3, 109, 5, 3, 11, 5390871748340311, 3, 5, 23, 3, 19, 901531657693541, 3, 79, 7, 3, 29, 5, 3, 4000100823063594, 379, 3, 5, 31, 3, 13, 11, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11039 : primeBand 11039 values11039=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11039 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 176625≤p) (hi : p<177137) : SquareGoal p := by
  apply primeBand_sound audit11039 pr mod (by omega)
  change p/16<11039+32
  omega
end PowerfulEuclid.Cube.Primitive
