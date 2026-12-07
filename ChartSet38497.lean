import LinearChartForms
import Form38497x9
import Form38497x119
namespace Cofactor38497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1277281366) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38497^2) : False := by
  apply PowerfulCofactorCharts.exclude 38497 1277281366 197 [(-38335,3528),(-10175,37128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38497Form9.verified
  · exact Cofactor38497Form119.verified
end Cofactor38497
