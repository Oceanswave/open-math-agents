import LinearChartForms
import Form37217x79
namespace Cofactor37217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1306402269) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37217^2) : False := by
  apply PowerfulCofactorCharts.exclude 37217 1306402269 193 [(-24735,27808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37217Form79.verified
end Cofactor37217
