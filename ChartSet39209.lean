import LinearChartForms
import Form39209x20
namespace Cofactor39209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261771335) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39209^2) : False := by
  apply PowerfulCofactorCharts.exclude 39209 1261771335 199 [(-38409,7880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39209Form20.verified
end Cofactor39209
