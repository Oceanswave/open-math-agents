import LinearChartForms
import Form40433x112
namespace Cofactor40433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1236176615) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40433^2) : False := by
  apply PowerfulCofactorCharts.exclude 40433 1236176615 202 [(-15345,37408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40433Form112.verified
end Cofactor40433
