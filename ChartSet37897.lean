import LinearChartForms
import Form37897x131
namespace Cofactor37897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1290727648) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37897^2) : False := by
  apply PowerfulCofactorCharts.exclude 37897 1290727648 195 [(-3575,37728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37897Form131.verified
end Cofactor37897
