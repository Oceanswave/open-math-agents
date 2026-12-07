import LinearChartForms
import Form43793x23
namespace Cofactor43793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1172109096) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43793^2) : False := by
  apply PowerfulCofactorCharts.exclude 43793 1172109096 210 [(-42735,9568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43793Form23.verified
end Cofactor43793
