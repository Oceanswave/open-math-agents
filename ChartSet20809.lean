import LinearChartForms
import Form20809x72
namespace Cofactor20809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1924880151) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20809^2) : False := by
  apply PowerfulCofactorCharts.exclude 20809 1924880151 145 [(-10441,18000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20809Form72.verified
end Cofactor20809
