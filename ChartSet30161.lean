import LinearChartForms
import Form30161x40
namespace Cofactor30161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1502936655) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30161^2) : False := by
  apply PowerfulCofactorCharts.exclude 30161 1502936655 174 [(-26961,13520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30161Form40.verified
end Cofactor30161
