import LinearChartForms
import Form38393x92
namespace Cofactor38393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1279586948) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38393^2) : False := by
  apply PowerfulCofactorCharts.exclude 38393 1279586948 196 [(-21465,31832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38393Form92.verified
end Cofactor38393
