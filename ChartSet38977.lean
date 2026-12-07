import LinearChartForms
import Form38977x121
namespace Cofactor38977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1266773282) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38977^2) : False := by
  apply PowerfulCofactorCharts.exclude 38977 1266773282 198 [(-9695,37752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38977Form121.verified
end Cofactor38977
