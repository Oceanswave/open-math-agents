import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14228 : List ℕ := [3, 5, 17, 3, 61, 9723784720390089, 3, 421, 11, 3, 37, 5, 3, 7, 8021416670650141, 3, 5, 113, 3, 11, 7, 3, 41, 107, 3, 4892360070880833, 5, 3, 4632401199888160, 5728939444313815, 3, 5, 151, 3, 7, 19, 3, 13, 18116309687800, 3, 167, 5, 3, 5935073185421242, 5897892632067112, 3, 5, 37, 3, 29, 13, 3, 11, 17, 3, 7, 5, 3, 7247952128303054, 6493766676555772, 3, 5, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14228 : primeBand 14228 values14228=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14228 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 227649≤p) (hi : p<228673) : SquareGoal p := by
  apply primeBand_sound audit14228 pr mod (by omega)
  change p/16<14228+64
  omega
end PowerfulEuclid.Cube.Primitive
