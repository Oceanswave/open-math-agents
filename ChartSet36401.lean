import LinearChartForms
import Form36401x76
import Form36401x124
namespace Cofactor36401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1325853760) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36401^2) : False := by
  apply PowerfulCofactorCharts.exclude 36401 1325853760 191 [(-24849,26600),(-5649,35960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36401Form76.verified
  · exact Cofactor36401Form124.verified
end Cofactor36401
