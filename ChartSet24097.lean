import LinearChartForms
import Form24097x36
namespace Cofactor24097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1745537497) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24097^2) : False := by
  apply PowerfulCofactorCharts.exclude 24097 1745537497 156 [(-21505,10872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24097Form36.verified
end Cofactor24097
