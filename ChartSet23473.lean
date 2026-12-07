import LinearChartForms
import Form23473x8
namespace Cofactor23473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1776337299) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23473^2) : False := by
  apply PowerfulCofactorCharts.exclude 23473 1776337299 154 [(-23345,2448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23473Form8.verified
end Cofactor23473
