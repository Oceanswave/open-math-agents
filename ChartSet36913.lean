import LinearChartForms
import Form36913x7
namespace Cofactor36913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1313565114) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36913^2) : False := by
  apply PowerfulCofactorCharts.exclude 36913 1313565114 193 [(-36815,2688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36913Form7.verified
end Cofactor36913
