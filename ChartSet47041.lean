import LinearChartForms
import Form47041x121
namespace Cofactor47041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1117515282) (cop : x.Coprime y) (eq : x^4+y^4=b^3*47041^2) : False := by
  apply PowerfulCofactorCharts.exclude 47041 1117515282 217 [(-17759,43560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor47041Form121.verified
end Cofactor47041
