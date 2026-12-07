import LinearChartForms
import Form36433x33
namespace Cofactor36433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1325077293) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36433^2) : False := by
  apply PowerfulCofactorCharts.exclude 36433 1325077293 191 [(-34255,12408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36433Form33.verified
end Cofactor36433
