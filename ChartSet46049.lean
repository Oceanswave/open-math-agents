import LinearChartForms
import Form46049x143
namespace Cofactor46049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1133507414) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46049^2) : False := by
  apply PowerfulCofactorCharts.exclude 46049 1133507414 215 [(-5151,45760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46049Form143.verified
end Cofactor46049
