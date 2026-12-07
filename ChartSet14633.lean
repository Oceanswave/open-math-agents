import LinearChartForms
import Form14633x83
namespace Cofactor14633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2434158867) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14633^2) : False := by
  apply PowerfulCofactorCharts.exclude 14633 2434158867 121 [(-855,14608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14633Form83.verified
end Cofactor14633
