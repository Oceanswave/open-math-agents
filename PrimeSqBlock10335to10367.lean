import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10335 : List ℕ := [7, 59, 3, 251, 5, 3, 2288738415882494, 7, 3, 5, 103, 3, 338895341729632, 602512057700270, 3, 3752220969382196, 4336276362192992, 3, 11, 5, 3, 7, 3757260316287254, 3, 5, 23, 3, 29, 7, 3, 13, 1626068627036779]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10335 : primeBand 10335 values10335=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10335 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 165361≤p) (hi : p<165873) : SquareGoal p := by
  apply primeBand_sound audit10335 pr mod (by omega)
  change p/16<10335+32
  omega
end PowerfulEuclid.Cube.Primitive
