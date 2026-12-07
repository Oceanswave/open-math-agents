import LinearChartForms
import Form22777x24
namespace Cofactor22777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1812341992) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22777^2) : False := by
  apply PowerfulCofactorCharts.exclude 22777 1812341992 151 [(-21625,7152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22777Form24.verified
end Cofactor22777
