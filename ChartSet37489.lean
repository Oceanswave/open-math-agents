import LinearChartForms
import Form37489x25
namespace Cofactor37489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1300075569) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37489^2) : False := by
  apply PowerfulCofactorCharts.exclude 37489 1300075569 194 [(-36239,9600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37489Form25.verified
end Cofactor37489
