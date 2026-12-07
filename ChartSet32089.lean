import LinearChartForms
import Form32089x120
namespace Cofactor32089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1442116609) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32089^2) : False := by
  apply PowerfulCofactorCharts.exclude 32089 1442116609 180 [(-3289,31920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32089Form120.verified
end Cofactor32089
