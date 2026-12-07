import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21001 : List ℕ := [11, 3, 7, 5, 3, 47, 27216085581796984, 3, 5, 7, 3, 11, 17, 3, 41, 31, 3, 523, 5, 3, 317, 18914195050049614, 3, 5, 13, 3, 19, 509, 3, 17, 7, 3, 23427211816018365, 5, 3, 12560778940423663, 21199904136615496, 3, 5, 227, 3, 197, 9807710850695196, 3, 7, 19, 3, 36488929025539682, 5, 3, 13, 7, 3, 5, 23, 3, 103, 26588166843117537, 3, 10896336473940700, 29380140455703962, 3, 29, 5, 3, 7, 11, 3, 5, 3749442350019532, 3, 11323170512376083, 7, 3, 38170603069113526, 6653087698041230, 3, 11, 5, 3, 17, 10451071354865000, 3, 5, 7263984149380544, 3, 7, 79, 3, 13, 15449638927900530, 3, 35709139006805326, 5, 3, 19531686671738841]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21001 : primeBand 21001 values21001=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21001 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 336017≤p) (hi : p<337553) : SquareGoal p := by
  apply primeBand_sound audit21001 pr mod (by omega)
  change p/16<21001+96
  omega
end PowerfulEuclid.Cube.Primitive
