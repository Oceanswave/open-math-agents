import LinearChartForms
import Form20897x49
namespace Cofactor20897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1919472403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20897^2) : False := by
  apply PowerfulCofactorCharts.exclude 20897 1919472403 145 [(-16095,13328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20897Form49.verified
end Cofactor20897
