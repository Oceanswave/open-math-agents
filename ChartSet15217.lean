import LinearChartForms
import Form15217x24
namespace Cofactor15217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2371474581) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15217^2) : False := by
  apply PowerfulCofactorCharts.exclude 15217 2371474581 124 [(-14065,5808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15217Form24.verified
end Cofactor15217
