import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values11935 : List ℕ := [17, 3, 11, 7, 3, 73, 913679319549714, 3, 5054594625708888, 5, 3, 851922528017353, 23, 3, 5, 263, 3, 7, 3974216506203479, 3, 77136607115329, 69221104252846, 3, 293, 5, 3, 211, 43, 3, 5, 1219157186276017, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit11935 : primeBand 11935 values11935=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom11935 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 190961≤p) (hi : p<191473) : SquareGoal p := by
  apply primeBand_sound audit11935 pr mod (by omega)
  change p/16<11935+32
  omega
end PowerfulEuclid.Cube.Primitive
