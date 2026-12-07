import LinearChartForms
import Form19081x75
namespace Cofactor19081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2039406253) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19081^2) : False := by
  apply PowerfulCofactorCharts.exclude 19081 2039406253 139 [(-7831,17400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19081Form75.verified
end Cofactor19081
