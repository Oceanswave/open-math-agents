import LinearChartForms
import Form14569x13
import Form14569x45
namespace Cofactor14569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2441282317) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14569^2) : False := by
  apply PowerfulCofactorCharts.exclude 14569 2441282317 121 [(-14231,3120),(-10519,10080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor14569Form13.verified
  · exact Cofactor14569Form45.verified
end Cofactor14569
