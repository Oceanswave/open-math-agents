import LinearChartForms
import Form20161x44
namespace Cofactor20161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1965907689) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20161^2) : False := by
  apply PowerfulCofactorCharts.exclude 20161 1965907689 142 [(-16289,11880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20161Form44.verified
end Cofactor20161
