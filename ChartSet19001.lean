import LinearChartForms
import Form19001x76
namespace Cofactor19001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2045126592) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19001^2) : False := by
  apply PowerfulCofactorCharts.exclude 19001 2045126592 138 [(-7449,17480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19001Form76.verified
end Cofactor19001
