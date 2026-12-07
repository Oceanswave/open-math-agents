import LinearChartForms
import Form20849x20
namespace Cofactor20849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1922417368) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20849^2) : False := by
  apply PowerfulCofactorCharts.exclude 20849 1922417368 145 [(-20049,5720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20849Form20.verified
end Cofactor20849
