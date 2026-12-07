import LinearChartForms
import Form38729x125
namespace Cofactor38729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1272175357) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38729^2) : False := by
  apply PowerfulCofactorCharts.exclude 38729 1272175357 197 [(-7479,38000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38729Form125.verified
end Cofactor38729
