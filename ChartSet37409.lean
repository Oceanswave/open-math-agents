import LinearChartForms
import Form37409x128
namespace Cofactor37409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1301928403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37409^2) : False := by
  apply PowerfulCofactorCharts.exclude 37409 1301928403 194 [(-4641,37120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37409Form128.verified
end Cofactor37409
