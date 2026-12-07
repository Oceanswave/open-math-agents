import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18505 : List ℕ := [31, 3, 277, 16748324641523071, 3, 73, 7, 3, 139, 5, 3, 13, 23957563616291745, 3, 5, 257, 3, 5251715039300307, 15710782617251038, 3, 7, 11, 3, 521, 5, 3, 17, 7, 3, 5, 13902224433646951, 3, 11, 19, 3, 29, 43, 3, 227, 5, 3, 7, 11160322022213964, 3, 5, 17069694677131915, 3, 8942547312210821, 7, 3, 13, 337, 3, 4123843829375995, 5, 3, 131, 47, 3, 5, 17, 3, 7, 13, 3, 11, 23, 3, 7921267966276092, 5, 3, 19, 2308460874816061, 3, 5, 373, 3, 17, 73, 3, 103, 13574031000214945, 3, 7, 5, 3, 26121159575508572, 11, 3, 5, 7, 3, 149, 29, 3, 10915921796073977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18505 : primeBand 18505 values18505=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18505 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 296081≤p) (hi : p<297617) : SquareGoal p := by
  apply primeBand_sound audit18505 pr mod (by omega)
  change p/16<18505+96
  omega
end PowerfulEuclid.Cube.Primitive
