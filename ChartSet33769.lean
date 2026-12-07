import LinearChartForms
import Form33769x37
namespace Cofactor33769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1393881008) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33769^2) : False := by
  apply PowerfulCofactorCharts.exclude 33769 1393881008 184 [(-31031,13320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33769Form37.verified
end Cofactor33769
