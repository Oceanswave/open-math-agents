import LinearChartForms
import Form20113x87
namespace Cofactor20113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1969034226) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20113^2) : False := by
  apply PowerfulCofactorCharts.exclude 20113 1969034226 142 [(-4975,19488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20113Form87.verified
end Cofactor20113
