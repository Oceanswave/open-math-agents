import LinearChartForms
import Form43481x59
namespace Cofactor43481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1177709428) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43481^2) : False := by
  apply PowerfulCofactorCharts.exclude 43481 1177709428 209 [(-36519,23600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43481Form59.verified
end Cofactor43481
