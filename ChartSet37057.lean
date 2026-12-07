import LinearChartForms
import Form37057x24
namespace Cofactor37057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1310159980) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37057^2) : False := by
  apply PowerfulCofactorCharts.exclude 37057 1310159980 193 [(-35905,9168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37057Form24.verified
end Cofactor37057
