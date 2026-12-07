import LinearChartForms
import Form39953x52
namespace Cofactor39953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1246057941) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39953^2) : False := by
  apply PowerfulCofactorCharts.exclude 39953 1246057941 200 [(-34545,20072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39953Form52.verified
end Cofactor39953
