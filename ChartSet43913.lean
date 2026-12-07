import LinearChartForms
import Form43913x52
namespace Cofactor43913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1169972792) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43913^2) : False := by
  apply PowerfulCofactorCharts.exclude 43913 1169972792 210 [(-38505,21112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43913Form52.verified
end Cofactor43913
