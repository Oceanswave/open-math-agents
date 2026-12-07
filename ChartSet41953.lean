import LinearChartForms
import Form41953x92
namespace Cofactor41953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1206134721) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41953^2) : False := by
  apply PowerfulCofactorCharts.exclude 41953 1206134721 205 [(-25025,33672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41953Form92.verified
end Cofactor41953
