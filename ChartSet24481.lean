import LinearChartForms
import Form24481x105
namespace Cofactor24481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1727236201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24481^2) : False := by
  apply PowerfulCofactorCharts.exclude 24481 1727236201 157 [(-2431,24360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24481Form105.verified
end Cofactor24481
