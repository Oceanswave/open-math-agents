import LinearChartForms
import Form20249x68
namespace Cofactor20249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1960207805) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20249^2) : False := by
  apply PowerfulCofactorCharts.exclude 20249 1960207805 143 [(-11001,17000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20249Form68.verified
end Cofactor20249
