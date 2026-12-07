import LinearChartForms
import Form40609x105
namespace Cofactor40609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1232602292) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40609^2) : False := by
  apply PowerfulCofactorCharts.exclude 40609 1232602292 202 [(-18559,36120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40609Form105.verified
end Cofactor40609
