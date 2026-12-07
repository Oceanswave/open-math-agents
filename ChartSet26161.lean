import LinearChartForms
import Form26161x81
namespace Cofactor26161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1652475162) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26161^2) : False := by
  apply PowerfulCofactorCharts.exclude 26161 1652475162 162 [(-13039,22680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26161Form81.verified
end Cofactor26161
