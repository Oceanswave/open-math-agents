import LinearChartForms
import Form31033x53
namespace Cofactor31033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1474648998) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31033^2) : False := by
  apply PowerfulCofactorCharts.exclude 31033 1474648998 177 [(-25415,17808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31033Form53.verified
end Cofactor31033
