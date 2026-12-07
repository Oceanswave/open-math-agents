import LinearChartForms
import Form38281x16
namespace Cofactor38281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1282081553) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38281^2) : False := by
  apply PowerfulCofactorCharts.exclude 38281 1282081553 196 [(-37769,6240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38281Form16.verified
end Cofactor38281
