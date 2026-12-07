import LinearChartForms
import Form33377x49
namespace Cofactor33377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1404773486) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33377^2) : False := by
  apply PowerfulCofactorCharts.exclude 33377 1404773486 183 [(-28575,17248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33377Form49.verified
end Cofactor33377
