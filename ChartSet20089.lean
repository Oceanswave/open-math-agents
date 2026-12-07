import LinearChartForms
import Form20089x80
namespace Cofactor20089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1970602163) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20089^2) : False := by
  apply PowerfulCofactorCharts.exclude 20089 1970602163 142 [(-7289,18720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20089Form80.verified
end Cofactor20089
