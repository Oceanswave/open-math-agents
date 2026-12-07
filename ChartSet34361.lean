import LinearChartForms
import Form34361x40
namespace Cofactor34361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1377824717) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34361^2) : False := by
  apply PowerfulCofactorCharts.exclude 34361 1377824717 186 [(-31161,14480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34361Form40.verified
end Cofactor34361
