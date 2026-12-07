import LinearChartForms
import Form44129x145
namespace Cofactor44129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1166151862) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44129^2) : False := by
  apply PowerfulCofactorCharts.exclude 44129 1166151862 211 [(-2079,44080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44129Form145.verified
end Cofactor44129
