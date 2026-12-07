import LinearChartForms
import Form30689x8
namespace Cofactor30689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1485648297) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30689^2) : False := by
  apply PowerfulCofactorCharts.exclude 30689 1485648297 176 [(-30561,2800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30689Form8.verified
end Cofactor30689
