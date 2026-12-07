import LinearChartForms
import Form22409x53
namespace Cofactor22409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1832129566) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22409^2) : False := by
  apply PowerfulCofactorCharts.exclude 22409 1832129566 150 [(-16791,14840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22409Form53.verified
end Cofactor22409
