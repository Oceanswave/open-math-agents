import LinearChartForms
import Form36809x85
namespace Cofactor36809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1316038178) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36809^2) : False := by
  apply PowerfulCofactorCharts.exclude 36809 1316038178 192 [(-22359,29240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36809Form85.verified
end Cofactor36809
