import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values13204 : List ℕ := [5, 3, 6212543210782032, 7872301132721737, 3, 5, 17, 3, 7, 11, 3, 850412807471935, 1753188237379780, 3, 19, 5, 3, 199, 89, 3, 5, 13, 3, 17, 113, 3, 7049262122244509, 139, 3, 7, 5, 3, 41844755898719, 19, 3, 5, 7, 3, 7132369996704573, 3898680552888764, 3, 67, 11, 3, 1508673972382754, 5, 3, 13, 43, 3, 5, 5780271018736237, 3, 11, 23, 3, 235813454102765, 7, 3, 4809532331222659, 5, 3, 31, 79]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit13204 : primeBand 13204 values13204=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom13204 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 211265≤p) (hi : p<212289) : SquareGoal p := by
  apply primeBand_sound audit13204 pr mod (by omega)
  change p/16<13204+64
  omega
end PowerfulEuclid.Cube.Primitive
