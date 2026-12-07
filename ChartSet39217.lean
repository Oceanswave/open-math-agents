import LinearChartForms
import Form39217x111
namespace Cofactor39217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261599734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39217^2) : False := by
  apply PowerfulCofactorCharts.exclude 39217 1261599734 199 [(-14575,36408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39217Form111.verified
end Cofactor39217
