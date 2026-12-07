import LinearChartForms
import Form44017x49
namespace Cofactor44017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1168129185) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44017^2) : False := by
  apply PowerfulCofactorCharts.exclude 44017 1168129185 210 [(-39215,19992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44017Form49.verified
end Cofactor44017
