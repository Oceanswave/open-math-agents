import LinearChartForms
import Form32297x16
namespace Cofactor32297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1435918239) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32297^2) : False := by
  apply PowerfulCofactorCharts.exclude 32297 1435918239 180 [(-31785,5728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32297Form16.verified
end Cofactor32297
