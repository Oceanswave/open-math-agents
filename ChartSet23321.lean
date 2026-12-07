import LinearChartForms
import Form23321x61
namespace Cofactor23321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1784047398) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23321^2) : False := by
  apply PowerfulCofactorCharts.exclude 23321 1784047398 153 [(-15879,17080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23321Form61.verified
end Cofactor23321
