import LinearChartForms
import Form19889x17
namespace Cofactor19889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1983790788) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19889^2) : False := by
  apply PowerfulCofactorCharts.exclude 19889 1983790788 142 [(-19311,4760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19889Form17.verified
end Cofactor19889
