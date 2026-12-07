import LinearChartForms
import Form15313x87
namespace Cofactor15313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2361552724) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15313^2) : False := by
  apply PowerfulCofactorCharts.exclude 15313 2361552724 124 [(-175,15312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15313Form87.verified
end Cofactor15313
