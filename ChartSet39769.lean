import LinearChartForms
import Form39769x112
namespace Cofactor39769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1249898424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39769^2) : False := by
  apply PowerfulCofactorCharts.exclude 39769 1249898424 200 [(-14681,36960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39769Form112.verified
end Cofactor39769
