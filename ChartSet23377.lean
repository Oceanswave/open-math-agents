import LinearChartForms
import Form23377x24
import Form23377x96
namespace Cofactor23377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1781197115) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23377^2) : False := by
  apply PowerfulCofactorCharts.exclude 23377 1781197115 153 [(-22225,7248),(-4945,22848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor23377Form24.verified
  · exact Cofactor23377Form96.verified
end Cofactor23377
