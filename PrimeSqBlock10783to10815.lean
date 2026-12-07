import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values10783 : List ℕ := [7, 3, 3031100367497432, 19, 3, 101, 5, 3, 3136505065755992, 466444611747347, 3, 5, 4610374586263386, 3, 7, 197, 3, 4547481406876173, 43, 3, 5038981301125753, 5, 3, 41, 13, 3, 5, 257, 3, 1357130521281063, 17, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit10783 : primeBand 10783 values10783=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom10783 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 172529≤p) (hi : p<173041) : SquareGoal p := by
  apply primeBand_sound audit10783 pr mod (by omega)
  change p/16<10783+32
  omega
end PowerfulEuclid.Cube.Primitive
