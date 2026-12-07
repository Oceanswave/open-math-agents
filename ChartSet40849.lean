import LinearChartForms
import Form40849x60
namespace Cofactor40849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1227769616) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40849^2) : False := by
  apply PowerfulCofactorCharts.exclude 40849 1227769616 203 [(-33649,23160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40849Form60.verified
end Cofactor40849
