import LinearChartForms
import Form16033x87
namespace Cofactor16033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2290311951) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16033^2) : False := by
  apply PowerfulCofactorCharts.exclude 16033 2290311951 127 [(-895,16008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16033Form87.verified
end Cofactor16033
