import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18313 : List ℕ := [113, 3, 7, 227, 3, 23, 5, 3, 13, 7, 3, 5, 23407616195720011, 3, 17, 11, 3, 313, 241, 3, 17880354521986022, 5, 3, 7, 29, 3, 5, 19550991228444950, 3, 10909962248193447, 7, 3, 37, 109, 3, 19, 5, 3, 6103188956861582, 3807496413815218, 3, 5, 10356046196748965, 3, 7, 22597665315562638, 3, 13, 11, 3, 101, 5, 3, 29, 19, 3, 5, 251, 3, 11, 13, 3, 15094754701538232, 269, 3, 7, 5, 3, 31, 37, 3, 5, 7, 3, 23, 239, 3, 6987849979891022, 41, 3, 10048092732703931, 5, 3, 12835418308273181, 24148156296554353, 3, 5, 83, 3, 79, 523, 3, 11, 7, 3, 21831567025741410]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18313 : primeBand 18313 values18313=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18313 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 293009≤p) (hi : p<294545) : SquareGoal p := by
  apply primeBand_sound audit18313 pr mod (by omega)
  change p/16<18313+96
  omega
end PowerfulEuclid.Cube.Primitive
