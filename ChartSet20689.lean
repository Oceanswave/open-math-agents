import LinearChartForms
import Form20689x33
import Form20689x95
namespace Cofactor20689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1932316080) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20689^2) : False := by
  apply PowerfulCofactorCharts.exclude 20689 1932316080 144 [(-18511,9240),(-2639,20520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor20689Form33.verified
  · exact Cofactor20689Form95.verified
end Cofactor20689
