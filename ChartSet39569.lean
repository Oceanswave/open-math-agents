import LinearChartForms
import Form39569x65
namespace Cofactor39569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1254106593) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39569^2) : False := by
  apply PowerfulCofactorCharts.exclude 39569 1254106593 199 [(-31119,24440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39569Form65.verified
end Cofactor39569
