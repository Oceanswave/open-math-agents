import LinearChartForms
import Form37889x100
namespace Cofactor37889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1290909328) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37889^2) : False := by
  apply PowerfulCofactorCharts.exclude 37889 1290909328 195 [(-17889,33400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37889Form100.verified
end Cofactor37889
