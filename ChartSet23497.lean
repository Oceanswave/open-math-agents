import LinearChartForms
import Form23497x36
namespace Cofactor23497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1775127518) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23497^2) : False := by
  apply PowerfulCofactorCharts.exclude 23497 1775127518 154 [(-20905,10728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23497Form36.verified
end Cofactor23497
