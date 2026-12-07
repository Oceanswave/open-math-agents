import LinearChartForms
import Form38569x60
namespace Cofactor38569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275691265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38569^2) : False := by
  apply PowerfulCofactorCharts.exclude 38569 1275691265 197 [(-31369,22440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38569Form60.verified
end Cofactor38569
