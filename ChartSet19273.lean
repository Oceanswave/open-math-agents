import LinearChartForms
import Form19273x43
namespace Cofactor19273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2025839120) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19273^2) : False := by
  apply PowerfulCofactorCharts.exclude 19273 2025839120 139 [(-15575,11352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19273Form43.verified
end Cofactor19273
