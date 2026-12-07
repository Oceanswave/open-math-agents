import LinearChartForms
import Form36161x44
namespace Cofactor36161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1331713737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36161^2) : False := by
  apply PowerfulCofactorCharts.exclude 36161 1331713737 191 [(-32289,16280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36161Form44.verified
end Cofactor36161
