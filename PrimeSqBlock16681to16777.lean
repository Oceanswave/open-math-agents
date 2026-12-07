import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values16681 : List ℕ := [14198287124025565, 3, 13, 5, 3, 12766282337796213, 2735267420327059, 3, 5, 97, 3, 43, 89, 3, 17, 13, 3, 7, 5, 3, 10348645863627825, 14365404052207165, 3, 5, 7, 3, 31, 23, 3, 41, 11, 3, 29, 5, 3, 71, 37, 3, 5, 7442811532751148, 3, 11, 5153711513571560, 3, 18049185506935143, 7, 3, 11233129547359825, 5, 3, 23, 14249547864994060, 3, 5, 13, 3, 281, 31, 3, 7, 5908109216306559, 3, 79, 5, 3, 17, 7, 3, 5, 283, 3, 19, 16024677463344590, 3, 11, 127, 3, 73, 5, 3, 7, 269, 3, 5, 313, 3, 59, 7, 3, 179, 19, 3, 167, 5, 3, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit16681 : primeBand 16681 values16681=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom16681 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 266897≤p) (hi : p<268433) : SquareGoal p := by
  apply primeBand_sound audit16681 pr mod (by omega)
  change p/16<16681+96
  omega
end PowerfulEuclid.Cube.Primitive
