import LinearChartForms
import Form44281x109
namespace Cofactor44281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1163481693) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44281^2) : False := by
  apply PowerfulCofactorCharts.exclude 44281 1163481693 211 [(-20519,39240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44281Form109.verified
end Cofactor44281
