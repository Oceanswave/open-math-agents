import LinearChartForms
import Form20281x20
import Form20281x84
namespace Cofactor20281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1958145344) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20281^2) : False := by
  apply PowerfulCofactorCharts.exclude 20281 1958145344 143 [(-19481,5640),(-6169,19320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor20281Form20.verified
  · exact Cofactor20281Form84.verified
end Cofactor20281
