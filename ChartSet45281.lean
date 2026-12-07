import LinearChartForms
import Form45281x40
namespace Cofactor45281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1146288216) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45281^2) : False := by
  apply PowerfulCofactorCharts.exclude 45281 1146288216 213 [(-42081,16720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45281Form40.verified
end Cofactor45281
