import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10463 : List ℕ := [3, 5, 3305840808257127, 3, 223, 7, 3, 2163886680458578, 864878184096550, 3, 17, 5, 3, 31, 2317662104825354, 3, 5, 73, 3, 7, 3691585698934292, 3, 11, 1154673971441420, 3, 1291571243362544, 5, 3, 229, 2035545442628366, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10463 : primeBand 10463 values10463=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10463 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 167409≤p) (hi : p<167921) : SquareGoal p := by
  apply primeBand_sound audit10463 pr mod (by omega)
  change p/16<10463+32
  omega
end PowerfulEuclid.Cube.Primitive
