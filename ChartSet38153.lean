import LinearChartForms
import Form38153x53
namespace Cofactor38153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1284947467) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38153^2) : False := by
  apply PowerfulCofactorCharts.exclude 38153 1284947467 196 [(-32535,19928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38153Form53.verified
end Cofactor38153
