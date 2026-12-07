import LinearChartForms
import Form14057x76
namespace Cofactor14057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2500207601) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14057^2) : False := by
  apply PowerfulCofactorCharts.exclude 14057 2500207601 119 [(-2505,13832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14057Form76.verified
end Cofactor14057
