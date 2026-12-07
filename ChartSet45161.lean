import LinearChartForms
import Form45161x56
namespace Cofactor45161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1148317899) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45161^2) : False := by
  apply PowerfulCofactorCharts.exclude 45161 1148317899 213 [(-38889,22960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45161Form56.verified
end Cofactor45161
