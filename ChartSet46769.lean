import LinearChartForms
import Form46769x112
namespace Cofactor46769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1121843936) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46769^2) : False := by
  apply PowerfulCofactorCharts.exclude 46769 1121843936 217 [(-21681,41440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46769Form112.verified
end Cofactor46769
