import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13524 : List ℕ := [5, 7360687301646947, 3, 7, 263, 3, 6202310997218638, 149, 3, 17, 5, 3, 1071019369488467, 13, 3, 5, 9012681546721826, 3, 389, 11, 3, 31, 73, 3, 7, 5, 3, 157, 29, 3, 5, 7, 3, 23, 53, 3, 19, 61, 3, 13, 5, 3, 1665354821487035, 17, 3, 5, 3753223800506913, 3, 37, 1559065657645879, 3, 3597894633096741, 7, 3, 89, 5, 3, 29, 2002195245282463, 3, 5, 8401736577031132, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13524 : primeBand 13524 values13524=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13524 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 216385≤p) (hi : p<217409) : SquareGoal p := by
  apply primeBand_sound audit13524 pr mod (by omega)
  change p/16<13524+64
  omega
end PowerfulEuclid.Cube.Primitive
