import LinearChartForms
import Form14401x1
namespace Cofactor14401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2460232025) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14401^2) : False := by
  apply PowerfulCofactorCharts.exclude 14401 2460232025 121 [(-14399,240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14401Form1.verified
end Cofactor14401
