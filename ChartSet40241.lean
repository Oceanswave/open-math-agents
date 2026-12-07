import LinearChartForms
import Form40241x121
namespace Cofactor40241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1240105569) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40241^2) : False := by
  apply PowerfulCofactorCharts.exclude 40241 1240105569 201 [(-10959,38720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40241Form121.verified
end Cofactor40241
