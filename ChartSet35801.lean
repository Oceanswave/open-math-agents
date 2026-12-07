import LinearChartForms
import Form35801x101
namespace Cofactor35801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1340626282) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35801^2) : False := by
  apply PowerfulCofactorCharts.exclude 35801 1340626282 190 [(-15399,32320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35801Form101.verified
end Cofactor35801
