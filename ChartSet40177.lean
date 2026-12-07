import LinearChartForms
import Form40177x24
namespace Cofactor40177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1241422172) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40177^2) : False := by
  apply PowerfulCofactorCharts.exclude 40177 1241422172 201 [(-39025,9552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40177Form24.verified
end Cofactor40177
