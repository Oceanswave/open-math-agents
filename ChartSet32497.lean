import LinearChartForms
import Form32497x39
namespace Cofactor32497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1430020689) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32497^2) : False := by
  apply PowerfulCofactorCharts.exclude 32497 1430020689 181 [(-29455,13728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32497Form39.verified
end Cofactor32497
