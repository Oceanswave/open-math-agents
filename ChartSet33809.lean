import LinearChartForms
import Form33809x65
namespace Cofactor33809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1392781375) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33809^2) : False := by
  apply PowerfulCofactorCharts.exclude 33809 1392781375 184 [(-25359,22360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33809Form65.verified
end Cofactor33809
