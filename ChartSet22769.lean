import LinearChartForms
import Form22769x100
namespace Cofactor22769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1812766484) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22769^2) : False := by
  apply PowerfulCofactorCharts.exclude 22769 1812766484 151 [(-2769,22600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22769Form100.verified
end Cofactor22769
