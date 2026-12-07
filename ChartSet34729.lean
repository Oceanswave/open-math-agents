import LinearChartForms
import Form34729x123
namespace Cofactor34729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1368074187) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34729^2) : False := by
  apply PowerfulCofactorCharts.exclude 34729 1368074187 187 [(-4471,34440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34729Form123.verified
end Cofactor34729
