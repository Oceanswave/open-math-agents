import LinearChartForms
import Form33721x120
namespace Cofactor33721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1395203437) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33721^2) : False := by
  apply PowerfulCofactorCharts.exclude 33721 1395203437 184 [(-4921,33360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33721Form120.verified
end Cofactor33721
