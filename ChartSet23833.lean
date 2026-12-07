import LinearChartForms
import Form23833x27
namespace Cofactor23833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1758404119) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23833^2) : False := by
  apply PowerfulCofactorCharts.exclude 23833 1758404119 155 [(-22375,8208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23833Form27.verified
end Cofactor23833
