import LinearChartForms
import Form45481x141
namespace Cofactor45481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1142925259) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45481^2) : False := by
  apply PowerfulCofactorCharts.exclude 45481 1142925259 214 [(-5719,45120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45481Form141.verified
end Cofactor45481
