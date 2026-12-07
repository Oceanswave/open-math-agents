import LinearChartForms
import Form44041x75
namespace Cofactor44041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1167704767) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44041^2) : False := by
  apply PowerfulCofactorCharts.exclude 44041 1167704767 210 [(-32791,29400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44041Form75.verified
end Cofactor44041
