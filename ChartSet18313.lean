import LinearChartForms
import Form18313x68
namespace Cofactor18313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2096033265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18313^2) : False := by
  apply PowerfulCofactorCharts.exclude 18313 2096033265 136 [(-9065,15912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18313Form68.verified
end Cofactor18313
