import LinearChartForms
import Form19961x19
namespace Cofactor19961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1979017515) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19961^2) : False := by
  apply PowerfulCofactorCharts.exclude 19961 1979017515 142 [(-19239,5320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19961Form19.verified
end Cofactor19961
