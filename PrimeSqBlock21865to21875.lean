import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values21865 : List ℕ := [27773862967517528, 3, 181, 73, 3, 11, 7, 3, 269, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit21865 : primeBand 21865 values21865=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom21865 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 349841≤p) (hi : p<350001) : SquareGoal p := by
  apply primeBand_sound audit21865 pr mod (by omega)
  change p/16<21865+10
  omega
end PowerfulEuclid.Cube.Primitive
