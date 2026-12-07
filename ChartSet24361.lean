import LinearChartForms
import Form24361x5
import Form24361x69
namespace Cofactor24361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1732903690) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24361^2) : False := by
  apply PowerfulCofactorCharts.exclude 24361 1732903690 157 [(-24311,1560),(-14839,19320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor24361Form5.verified
  · exact Cofactor24361Form69.verified
end Cofactor24361
