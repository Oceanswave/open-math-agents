import LinearChartForms
import Form30497x44
namespace Cofactor30497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1491877238) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30497^2) : False := by
  apply PowerfulCofactorCharts.exclude 30497 1491877238 175 [(-26625,14872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30497Form44.verified
end Cofactor30497
