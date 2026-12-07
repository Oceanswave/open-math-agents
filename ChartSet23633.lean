import LinearChartForms
import Form23633x23
namespace Cofactor23633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1768310793) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23633^2) : False := by
  apply PowerfulCofactorCharts.exclude 23633 1768310793 154 [(-22575,6992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23633Form23.verified
end Cofactor23633
