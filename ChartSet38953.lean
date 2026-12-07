import LinearChartForms
import Form38953x12
namespace Cofactor38953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1267293557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38953^2) : False := by
  apply PowerfulCofactorCharts.exclude 38953 1267293557 198 [(-38665,4728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38953Form12.verified
end Cofactor38953
