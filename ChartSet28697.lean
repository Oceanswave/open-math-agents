import LinearChartForms
import Form28697x101
namespace Cofactor28697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1553627271) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28697^2) : False := by
  apply PowerfulCofactorCharts.exclude 28697 1553627271 170 [(-8295,27472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28697Form101.verified
end Cofactor28697
