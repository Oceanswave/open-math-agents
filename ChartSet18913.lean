import LinearChartForms
import Form18913x12
namespace Cofactor18913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2051465507) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18913^2) : False := by
  apply PowerfulCofactorCharts.exclude 18913 2051465507 138 [(-18625,3288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18913Form12.verified
end Cofactor18913
