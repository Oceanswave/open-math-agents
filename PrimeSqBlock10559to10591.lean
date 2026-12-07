import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10559 : List ℕ := [3, 13, 1237051434369161, 3, 3879031677633688, 5, 3, 7, 23, 3, 5, 131, 3, 47, 7, 3, 17, 4341627449252400, 3, 4314555547961539, 5, 3, 79, 4794915351737696, 3, 5, 460824514382458, 3, 7, 4609641462925633, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10559 : primeBand 10559 values10559=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10559 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 168945≤p) (hi : p<169457) : SquareGoal p := by
  apply primeBand_sound audit10559 pr mod (by omega)
  change p/16<10559+32
  omega
end PowerfulEuclid.Cube.Primitive
