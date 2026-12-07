import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13652 : List ℕ := [3, 7, 5, 3, 151, 6125290025508151, 3, 5, 7, 3, 79, 71, 3, 7573659439612159, 8269639697004496, 3, 29, 5, 3, 2261582759670540, 23, 3, 5, 11, 3, 5107693545597600, 9661220682301494, 3, 13, 7, 3, 37, 5, 3, 11, 2437303234649632, 3, 5, 4773114932507031, 3, 73, 13, 3, 7, 419, 3, 9918927574793082, 5, 3, 4072053415330106, 7, 3, 5, 8929380078884009, 3, 3204625290833369, 11, 3, 5762315774157746, 154496061250918, 3, 1643744196125170, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13652 : primeBand 13652 values13652=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13652 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 218433≤p) (hi : p<219457) : SquareGoal p := by
  apply primeBand_sound audit13652 pr mod (by omega)
  change p/16<13652+64
  omega
end PowerfulEuclid.Cube.Primitive
