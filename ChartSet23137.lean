import LinearChartForms
import Form23137x49
import Form23137x104
namespace Cofactor23137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1793493484) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23137^2) : False := by
  apply PowerfulCofactorCharts.exclude 23137 1793493484 153 [(-18335,14112),(-1505,23088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor23137Form49.verified
  · exact Cofactor23137Form104.verified
end Cofactor23137
