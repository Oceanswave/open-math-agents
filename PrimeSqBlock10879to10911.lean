import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10879 : List ℕ := [5, 3, 7, 157, 3, 5, 13, 3, 43, 7, 3, 4782048833730016, 5028102118322624, 3, 2263875411524300, 5, 3, 3677899722717870, 79, 3, 5, 19, 3, 7, 11, 3, 2218361070199451, 211, 3, 37, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10879 : primeBand 10879 values10879=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10879 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 174065≤p) (hi : p<174577) : SquareGoal p := by
  apply primeBand_sound audit10879 pr mod (by omega)
  change p/16<10879+32
  omega
end PowerfulEuclid.Cube.Primitive
