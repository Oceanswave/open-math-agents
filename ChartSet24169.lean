import LinearChartForms
import Form24169x12
namespace Cofactor24169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1742069109) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24169^2) : False := by
  apply PowerfulCofactorCharts.exclude 24169 1742069109 156 [(-23881,3720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24169Form12.verified
end Cofactor24169
