import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20713 : List ℕ := [13, 3, 11, 7, 3, 26701116579307804, 5, 3, 22704838198429125, 1907184364613517, 3, 5, 223, 3, 541, 41, 3, 7, 430111808517055, 3, 23, 5, 3, 27390095460338655, 7, 3, 5, 22886189081289857, 3, 19, 20702091535073933, 3, 18511448119731571, 5645920966339121, 3, 11, 5, 3, 7, 13, 3, 5, 22240092983610969, 3, 11707917876164320, 7, 3, 17244138044118061, 19, 3, 71, 5, 3, 53, 21822633985515003, 3, 5, 11, 3, 7, 29, 3, 17, 17447933096085812, 3, 13, 5, 3, 11, 11002384529586501, 3, 5, 17146198446385238, 3, 37, 131, 3, 36505311258952121, 13, 3, 7, 5, 3, 229, 269, 3, 5, 7, 3, 23, 11, 3, 3410945886700697, 463, 3, 577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20713 : primeBand 20713 values20713=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20713 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 331409≤p) (hi : p<332945) : SquareGoal p := by
  apply primeBand_sound audit20713 pr mod (by omega)
  change p/16<20713+96
  omega
end PowerfulEuclid.Cube.Primitive
