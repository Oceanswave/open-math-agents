import LinearChartForms
import Form24953x43
namespace Cofactor24953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1705385855) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24953^2) : False := by
  apply PowerfulCofactorCharts.exclude 24953 1705385855 158 [(-21255,13072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24953Form43.verified
end Cofactor24953
