import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values19177 : List ℕ := [17, 3, 5, 397, 3, 6748314629966464, 7, 3, 89, 11, 3, 23995603210395821, 5, 3, 199, 13, 3, 5, 26732313723106140, 3, 7, 17627483322084428, 3, 4030275108101774, 71, 3, 19, 5, 3, 487, 29, 3, 5, 20180606700067051, 3, 97, 19254783030296760, 3, 23, 131, 3, 7, 5, 3, 22712163804892382, 19, 3, 5, 7, 3, 238790692602188, 17, 3, 11, 13, 3, 37, 5, 3, 29, 233, 3, 5, 73, 3, 23850163480863012, 151, 3, 17, 7, 3, 16324021660249036, 5, 3, 21987173131199722, 11, 3, 5, 2615160420702644, 3, 13, 23832974266524346, 3, 7, 23, 3, 11, 5, 3, 281, 7, 3, 5, 13, 3, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit19177 : primeBand 19177 values19177=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom19177 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 306833≤p) (hi : p<308369) : SquareGoal p := by
  apply primeBand_sound audit19177 pr mod (by omega)
  change p/16<19177+96
  omega
end PowerfulEuclid.Cube.Primitive
