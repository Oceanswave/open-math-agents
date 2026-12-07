import LinearChartForms
import Form14153x52
namespace Cofactor14153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2488888818) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14153^2) : False := by
  apply PowerfulCofactorCharts.exclude 14153 2488888818 119 [(-8745,11128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14153Form52.verified
end Cofactor14153
