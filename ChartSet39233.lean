import LinearChartForms
import Form39233x127
namespace Cofactor39233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261256707) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39233^2) : False := by
  apply PowerfulCofactorCharts.exclude 39233 1261256707 199 [(-6975,38608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39233Form127.verified
end Cofactor39233
