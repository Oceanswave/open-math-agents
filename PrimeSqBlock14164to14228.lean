import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values14164 : List ℕ := [5, 3, 8809049214315998, 83, 3, 5, 11, 3, 7422086804672625, 297678317552992, 3, 337, 2374626135606886, 3, 7, 5, 3, 11, 2991877369046038, 3, 5, 7, 3, 13, 137, 3, 29, 47, 3, 1728348338556864, 5, 3, 17, 4606042455292917, 3, 5, 13, 3, 9419022572010941, 11, 3, 2666213106780359, 7, 3, 281, 5, 3, 190651295832509, 8447514725115360, 3, 5, 79, 3, 10887545943734342, 615163319917486, 3, 7, 11251229659143114, 3, 11048894834264776, 5, 3, 13, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit14164 : primeBand 14164 values14164=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom14164 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 226625≤p) (hi : p<227649) : SquareGoal p := by
  apply primeBand_sound audit14164 pr mod (by omega)
  change p/16<14164+64
  omega
end PowerfulEuclid.Cube.Primitive
