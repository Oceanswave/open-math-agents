import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21577 : List ℕ := [7, 3, 5, 449, 3, 127, 19308692481703325, 3, 29, 137, 3, 89, 5, 3, 7, 35949145456386540, 3, 5, 11, 3, 13, 7, 3, 852714956081442, 37, 3, 179, 5, 3, 11, 23, 3, 5, 13, 3, 7, 61, 3, 71, 19, 3, 11227319116350987, 5, 3, 15853390232665393, 32092136983326112, 3, 5, 17, 3, 293, 11, 3, 23, 21453838774697390, 3, 7, 5, 3, 13, 43, 3, 5, 7, 3, 17, 29, 3, 23941296478694920, 12513988752849183, 3, 31788539248620005, 5, 3, 36989051883615759, 28086134287698561, 3, 5, 317, 3, 419, 21689480195235876, 3, 188343187188574, 7, 3, 271, 5, 3, 26856732203922839, 31, 3, 5, 21713331559801858, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21577 : primeBand 21577 values21577=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21577 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 345233≤p) (hi : p<346769) : SquareGoal p := by
  apply primeBand_sound audit21577 pr mod (by omega)
  change p/16<21577+96
  omega
end PowerfulEuclid.Cube.Primitive
