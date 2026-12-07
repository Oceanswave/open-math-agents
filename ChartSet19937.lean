import LinearChartForms
import Form19937x76
namespace Cofactor19937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1980605414) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19937^2) : False := by
  apply PowerfulCofactorCharts.exclude 19937 1980605414 142 [(-8385,18088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19937Form76.verified
end Cofactor19937
