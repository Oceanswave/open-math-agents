import LinearChartForms
import Form33113x92
namespace Cofactor33113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1412230158) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33113^2) : False := by
  apply PowerfulCofactorCharts.exclude 33113 1412230158 182 [(-16185,28888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33113Form92.verified
end Cofactor33113
