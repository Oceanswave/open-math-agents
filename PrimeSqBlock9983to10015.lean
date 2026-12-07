import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values9983 : List ℕ := [3, 5, 7, 3, 1794288937710100, 13, 3, 11, 2341866145189704, 3, 281, 5, 3, 2836026151850532, 17, 3, 5, 3961674160460751, 3, 2241280214898636, 1939118982481593, 3, 3815263136874256, 7, 3, 47, 5, 3, 31, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit9983 : primeBand 9983 values9983=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom9983 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 159729≤p) (hi : p<160241) : SquareGoal p := by
  apply primeBand_sound audit9983 pr mod (by omega)
  change p/16<9983+32
  omega
end PowerfulEuclid.Cube.Primitive
