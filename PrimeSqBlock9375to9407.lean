import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9375 : List ℕ := [47575206263265, 7, 3, 181, 5, 3, 1667753013071965, 43, 3, 5, 11, 3, 3313737736672582, 3305697735837808, 3, 7, 31, 3, 137, 5, 3, 11, 7, 3, 5, 55552269746750, 3, 17, 13, 3, 29, 2253269151834970]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9375 : primeBand 9375 values9375=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9375 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 150001≤p) (hi : p<150513) : SquareGoal p := by
  apply primeBand_sound audit9375 pr mod (by omega)
  change p/16<9375+32
  omega
end PowerfulEuclid.Cube.Primitive
