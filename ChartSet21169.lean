import LinearChartForms
import Form21169x12
namespace Cofactor21169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1902994818) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21169^2) : False := by
  apply PowerfulCofactorCharts.exclude 21169 1902994818 146 [(-20881,3480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21169Form12.verified
end Cofactor21169
