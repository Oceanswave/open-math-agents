import LinearChartForms
import Form36313x108
namespace Cofactor36313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1327994922) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36313^2) : False := by
  apply PowerfulCofactorCharts.exclude 36313 1327994922 191 [(-12985,33912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36313Form108.verified
end Cofactor36313
