import LinearChartForms
import Form30937x101
namespace Cofactor30937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1477698059) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30937^2) : False := by
  apply PowerfulCofactorCharts.exclude 30937 1477698059 176 [(-10535,29088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30937Form101.verified
end Cofactor30937
