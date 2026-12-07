import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19465 : List ℕ := [13, 3, 23921397292321044, 23, 3, 7, 18738395345830885, 3, 4218833435625667, 5, 3, 67, 7, 3, 5, 19821208969286948, 3, 18990795225126230, 11, 3, 71, 139, 3, 19, 5, 3, 7, 37, 3, 5, 271, 3, 29, 7, 3, 17, 509, 3, 97, 5, 3, 461, 19, 3, 5, 3986406305408793, 3, 7, 27973297473746403, 3, 20172536761377641, 11, 3, 19207169065060787, 5, 3, 547, 15588327938254146, 3, 5, 951816474430630, 3, 11, 31, 3, 13, 137, 3, 7, 5, 3, 241, 23, 3, 5, 7, 3, 7991178563975045, 13, 3, 19, 13084389792860425, 3, 257, 5, 3, 17, 307, 3, 5, 29, 3, 211, 14564915464522625, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19465 : primeBand 19465 values19465=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19465 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 311441≤p) (hi : p<312977) : SquareGoal p := by
  apply primeBand_sound audit19465 pr mod (by omega)
  change p/16<19465+96
  omega
end PowerfulEuclid.Cube.Primitive
