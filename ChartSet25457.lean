import LinearChartForms
import Form25457x104
namespace Cofactor25457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1682801999) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25457^2) : False := by
  apply PowerfulCofactorCharts.exclude 25457 1682801999 160 [(-3825,25168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25457Form104.verified
end Cofactor25457
