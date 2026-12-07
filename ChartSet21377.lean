import LinearChartForms
import Form21377x89
namespace Cofactor21377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1890630513) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21377^2) : False := by
  apply PowerfulCofactorCharts.exclude 21377 1890630513 147 [(-5535,20648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21377Form89.verified
end Cofactor21377
