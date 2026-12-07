import LinearChartForms
import Form36497x4
namespace Cofactor36497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1323527764) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36497^2) : False := by
  apply PowerfulCofactorCharts.exclude 36497 1323527764 192 [(-36465,1528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36497Form4.verified
end Cofactor36497
