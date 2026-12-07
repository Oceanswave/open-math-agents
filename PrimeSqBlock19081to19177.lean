import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19081 : List ℕ := [5031211906652391, 3, 489155611691726, 5, 3, 9871399896410447, 11, 3, 5, 5890752143367406, 3, 7, 7350219814279817, 3, 25301796900997521, 89, 3, 11, 5, 3, 13, 18317244612596154, 3, 5, 239, 3, 311, 19, 3, 18990562267985276, 167, 3, 7, 5, 3, 24440507740800415, 27655669708407858, 3, 5, 7, 3, 37, 23, 3, 31, 17, 3, 5519781636308997, 5, 3, 11, 443, 3, 5, 211, 3, 25586786774201900, 8218971795951997, 3, 13, 7, 3, 17, 5, 3, 19, 83, 3, 5, 347, 3, 181, 11, 3, 7, 31, 3, 4411620678694485, 5, 3, 25013995340572622, 7, 3, 5, 19, 3, 73, 22564224792614509, 3, 41, 101, 3, 47, 5, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19081 : primeBand 19081 values19081=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19081 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 305297≤p) (hi : p<306833) : SquareGoal p := by
  apply primeBand_sound audit19081 pr mod (by omega)
  change p/16<19081+96
  omega
end PowerfulEuclid.Cube.Primitive
