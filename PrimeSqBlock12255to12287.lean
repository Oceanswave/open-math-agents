import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values12255 : List ℕ := [3973239520571407, 11, 3, 17, 5, 3, 551348156570546, 6424387725673992, 3, 5, 311, 3, 7, 19, 3, 137, 6598854568505948, 3, 131, 5, 3, 13, 37, 3, 5, 61, 3, 41, 59, 3, 7107768607925150, 53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit12255 : primeBand 12255 values12255=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom12255 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 196081≤p) (hi : p<196593) : SquareGoal p := by
  apply primeBand_sound audit12255 pr mod (by omega)
  change p/16<12255+32
  omega
end PowerfulEuclid.Cube.Primitive
