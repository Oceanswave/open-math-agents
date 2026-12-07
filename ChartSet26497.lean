import LinearChartForms
import Form26497x24
namespace Cofactor26497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1638475797) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26497^2) : False := by
  apply PowerfulCofactorCharts.exclude 26497 1638475797 163 [(-25345,7728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26497Form24.verified
end Cofactor26497
