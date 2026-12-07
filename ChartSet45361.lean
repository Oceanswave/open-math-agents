import LinearChartForms
import Form45361x145
namespace Cofactor45361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1144940068) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45361^2) : False := by
  apply PowerfulCofactorCharts.exclude 45361 1144940068 213 [(-3311,45240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45361Form145.verified
end Cofactor45361
