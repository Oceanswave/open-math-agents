import LinearChartForms
import Form34033x52
namespace Cofactor34033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1386663269) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34033^2) : False := by
  apply PowerfulCofactorCharts.exclude 34033 1386663269 185 [(-28625,18408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34033Form52.verified
end Cofactor34033
