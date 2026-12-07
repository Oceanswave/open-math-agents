import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20041 : List ℕ := [19980417013556797, 3, 23, 5, 3, 43, 37, 3, 5, 13, 3, 32099226123378051, 71, 3, 11, 223, 3, 7, 5, 3, 17, 257, 3, 5, 7, 3, 12752685776755096, 547, 3, 317, 59, 3, 4535517750877166, 5, 3, 13, 11, 3, 5, 101, 3, 19215500735533824, 11983180638395901, 3, 97, 7, 3, 11, 5, 3, 521, 563, 3, 5, 17, 3, 17497764760566088, 19357254971625445, 3, 7, 32755953735725277, 3, 263, 5, 3, 29, 7, 3, 5, 11, 3, 17, 41, 3, 13, 73, 3, 17362558590991508, 5, 3, 7, 173, 3, 5, 10116701034213893, 3, 251, 7, 3, 53, 25819030567054258, 3, 131, 5, 3, 107]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20041 : primeBand 20041 values20041=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20041 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 320657≤p) (hi : p<322193) : SquareGoal p := by
  apply primeBand_sound audit20041 pr mod (by omega)
  change p/16<20041+96
  omega
end PowerfulEuclid.Cube.Primitive
