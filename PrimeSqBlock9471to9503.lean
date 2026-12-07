import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9471 : List ℕ := [1365896702494683, 147785599106122, 3, 5, 19, 3, 53, 139, 3, 3415801866109075, 7, 3, 2258805221934880, 5, 3, 23, 17, 3, 5, 2616113822645519, 3, 29, 67, 3, 7, 539912298301401, 3, 1108344759679947, 5, 3, 3422951828592509, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9471 : primeBand 9471 values9471=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9471 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 151537≤p) (hi : p<152049) : SquareGoal p := by
  apply primeBand_sound audit9471 pr mod (by omega)
  change p/16<9471+32
  omega
end PowerfulEuclid.Cube.Primitive
