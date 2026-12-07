import LinearChartForms
import Form36601x75
import Form36601x120
namespace Cofactor36601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1321019414) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36601^2) : False := by
  apply PowerfulCofactorCharts.exclude 36601 1321019414 192 [(-25351,26400),(-7801,35760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36601Form75.verified
  · exact Cofactor36601Form120.verified
end Cofactor36601
