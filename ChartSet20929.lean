import LinearChartForms
import Form20929x52
namespace Cofactor20929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1917515349) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20929^2) : False := by
  apply PowerfulCofactorCharts.exclude 20929 1917515349 145 [(-15521,14040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20929Form52.verified
end Cofactor20929
