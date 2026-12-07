import LinearChartForms
import Form35209x53
import Form35209x75
namespace Cofactor35209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1355611904) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35209^2) : False := by
  apply PowerfulCofactorCharts.exclude 35209 1355611904 188 [(-29591,19080),(-23959,25800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35209Form53.verified
  · exact Cofactor35209Form75.verified
end Cofactor35209
