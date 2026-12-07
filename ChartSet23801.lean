import LinearChartForms
import Form23801x40
namespace Cofactor23801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1759979860) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23801^2) : False := by
  apply PowerfulCofactorCharts.exclude 23801 1759979860 155 [(-20601,11920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23801Form40.verified
end Cofactor23801
