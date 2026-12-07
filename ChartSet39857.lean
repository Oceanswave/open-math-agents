import LinearChartForms
import Form39857x16
namespace Cofactor39857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1248057985) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39857^2) : False := by
  apply PowerfulCofactorCharts.exclude 39857 1248057985 200 [(-39345,6368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39857Form16.verified
end Cofactor39857
