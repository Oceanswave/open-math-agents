import LinearChartForms
import Form23537x71
namespace Cofactor23537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1773115785) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23537^2) : False := by
  apply PowerfulCofactorCharts.exclude 23537 1773115785 154 [(-13455,19312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23537Form71.verified
end Cofactor23537
