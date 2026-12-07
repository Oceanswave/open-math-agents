import LinearChartForms
import Form30137x104
namespace Cofactor30137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1503734471) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30137^2) : False := by
  apply PowerfulCofactorCharts.exclude 30137 1503734471 174 [(-8505,28912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30137Form104.verified
end Cofactor30137
