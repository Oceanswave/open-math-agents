import LinearChartForms
import Form21617x79
namespace Cofactor21617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1876610834) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21617^2) : False := by
  apply PowerfulCofactorCharts.exclude 21617 1876610834 148 [(-9135,19592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21617Form79.verified
end Cofactor21617
