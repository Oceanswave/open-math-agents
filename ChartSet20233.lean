import LinearChartForms
import Form20233x53
namespace Cofactor20233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1961241074) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20233^2) : False := by
  apply PowerfulCofactorCharts.exclude 20233 1961241074 143 [(-14615,13992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20233Form53.verified
end Cofactor20233
