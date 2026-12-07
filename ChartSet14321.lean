import LinearChartForms
import Form14321x80
namespace Cofactor14321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2469385751) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14321^2) : False := by
  apply PowerfulCofactorCharts.exclude 14321 2469385751 120 [(-1521,14240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14321Form80.verified
end Cofactor14321
