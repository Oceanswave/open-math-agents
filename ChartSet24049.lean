import LinearChartForms
import Form24049x60
namespace Cofactor24049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1747859366) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24049^2) : False := by
  apply PowerfulCofactorCharts.exclude 24049 1747859366 156 [(-16849,17160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24049Form60.verified
end Cofactor24049
