import LinearChartForms
import Form43441x96
namespace Cofactor43441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1178432265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43441^2) : False := by
  apply PowerfulCofactorCharts.exclude 43441 1178432265 209 [(-25009,35520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43441Form96.verified
end Cofactor43441
