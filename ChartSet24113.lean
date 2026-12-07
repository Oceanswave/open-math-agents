import LinearChartForms
import Form24113x47
namespace Cofactor24113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1744765252) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24113^2) : False := by
  apply PowerfulCofactorCharts.exclude 24113 1744765252 156 [(-19695,13912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24113Form47.verified
end Cofactor24113
