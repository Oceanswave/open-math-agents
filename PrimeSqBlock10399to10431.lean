import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10399 : List ℕ := [5, 3, 2714662755958968, 149, 3, 5, 7, 3, 73, 11, 3, 224851031083734, 157, 3, 954351443143240, 5, 3, 47571198554030, 13, 3, 5, 29, 3, 17, 79, 3, 19, 7, 3, 2295515563971487, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10399 : primeBand 10399 values10399=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10399 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 166385≤p) (hi : p<166897) : SquareGoal p := by
  apply primeBand_sound audit10399 pr mod (by omega)
  change p/16<10399+32
  omega
end PowerfulEuclid.Cube.Primitive
