import LinearChartForms
import Form32833x57
namespace Cofactor32833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1420247793) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32833^2) : False := by
  apply PowerfulCofactorCharts.exclude 32833 1420247793 182 [(-26335,19608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32833Form57.verified
end Cofactor32833
