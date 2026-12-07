import LinearChartForms
import Form19777x56
namespace Cofactor19777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1991273398) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19777^2) : False := by
  apply PowerfulCofactorCharts.exclude 19777 1991273398 141 [(-13505,14448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19777Form56.verified
end Cofactor19777
