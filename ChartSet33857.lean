import LinearChartForms
import Form33857x1
namespace Cofactor33857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1391464675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33857^2) : False := by
  apply PowerfulCofactorCharts.exclude 33857 1391464675 185 [(-33855,368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33857Form1.verified
end Cofactor33857
