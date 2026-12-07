import LinearChartForms
import Form20681x85
namespace Cofactor20681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1932814364) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20681^2) : False := by
  apply PowerfulCofactorCharts.exclude 20681 1932814364 144 [(-6231,19720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20681Form85.verified
end Cofactor20681
