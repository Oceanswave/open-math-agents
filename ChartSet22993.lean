import LinearChartForms
import Form22993x33
namespace Cofactor22993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1800973855) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22993^2) : False := by
  apply PowerfulCofactorCharts.exclude 22993 1800973855 152 [(-20815,9768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22993Form33.verified
end Cofactor22993
