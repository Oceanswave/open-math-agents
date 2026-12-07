import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21289 : List ℕ := [5, 3, 2200678860906341, 101, 3, 5, 29, 3, 7, 11, 3, 35632773660594812, 499, 3, 32732343512664389, 5, 3, 13998751201420778, 38113907617935938, 3, 5, 59, 3, 19, 107, 3, 10639174287152966, 25228764140773087, 3, 7, 5, 3, 89, 389, 3, 5, 7, 3, 32178122103258370, 127, 3, 20681416418704630, 11, 3, 173, 5, 3, 17, 13, 3, 5, 557, 3, 11, 41, 3, 16366955897447493, 7, 3, 32894601132516127, 5, 3, 25515523736493821, 67, 3, 5, 4877726087885790, 3, 31, 2435793005648251, 3, 7, 28049275611066128, 3, 13, 5, 3, 103, 7, 3, 5, 17, 3, 18504783858208662, 569, 3, 11, 13, 3, 2953017563047122, 5, 3, 7, 29, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21289 : primeBand 21289 values21289=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21289 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 340625≤p) (hi : p<342161) : SquareGoal p := by
  apply primeBand_sound audit21289 pr mod (by omega)
  change p/16<21289+96
  omega
end PowerfulEuclid.Cube.Primitive
