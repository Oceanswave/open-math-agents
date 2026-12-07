import LinearChartForms
import Form43313x7
namespace Cofactor43313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1180752818) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43313^2) : False := by
  apply PowerfulCofactorCharts.exclude 43313 1180752818 209 [(-43215,2912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43313Form7.verified
end Cofactor43313
