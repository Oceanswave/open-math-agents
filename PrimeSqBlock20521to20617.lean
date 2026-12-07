import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values20521 : List ℕ := [313, 3, 41, 5, 3, 23, 7, 3, 5, 32748285893761794, 3, 704274268252371, 19, 3, 79, 47, 3, 347, 5, 3, 7, 103, 3, 5, 28689993883473686, 3, 34615085868468017, 7, 3, 11, 31, 3, 1297225260522881, 5, 3, 25165306760813443, 13, 3, 5, 30509671504134224, 3, 7, 184020544742771, 3, 37, 127, 3, 26409577015003472, 5, 3, 17, 11, 3, 5, 27213861730132843, 3, 27578986469221167, 337, 3, 35037636285778358, 1191422084638252, 3, 7, 5, 3, 227, 7628824294375895, 3, 5, 7, 3, 26871780760247755, 1744336319177221, 3, 23, 13, 3, 139, 5, 3, 25796604856231754, 37, 3, 5, 11, 3, 53, 2124448303754381, 3, 12135179826994597, 7, 3, 31, 5, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit20521 : primeBand 20521 values20521=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom20521 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 328337≤p) (hi : p<329873) : SquareGoal p := by
  apply primeBand_sound audit20521 pr mod (by omega)
  change p/16<20521+96
  omega
end PowerfulEuclid.Cube.Primitive
