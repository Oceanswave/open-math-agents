import LinearChartForms
import Form21313x72
namespace Cofactor21313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1894413490) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21313^2) : False := by
  apply PowerfulCofactorCharts.exclude 21313 1894413490 146 [(-10945,18288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21313Form72.verified
end Cofactor21313
