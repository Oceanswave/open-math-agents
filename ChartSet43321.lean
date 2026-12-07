import LinearChartForms
import Form43321x36
namespace Cofactor43321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1180607448) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43321^2) : False := by
  apply PowerfulCofactorCharts.exclude 43321 1180607448 209 [(-40729,14760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43321Form36.verified
end Cofactor43321
