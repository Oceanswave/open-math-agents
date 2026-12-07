import LinearChartForms
import Form33073x72
namespace Cofactor33073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1413368606) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33073^2) : False := by
  apply PowerfulCofactorCharts.exclude 33073 1413368606 182 [(-22705,24048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33073Form72.verified
end Cofactor33073
