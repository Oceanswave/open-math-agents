import LinearChartForms
import Form23977x64
namespace Cofactor23977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1751356689) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23977^2) : False := by
  apply PowerfulCofactorCharts.exclude 23977 1751356689 155 [(-15785,18048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23977Form64.verified
end Cofactor23977
