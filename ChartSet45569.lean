import LinearChartForms
import Form45569x25
namespace Cofactor45569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1141453355) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45569^2) : False := by
  apply PowerfulCofactorCharts.exclude 45569 1141453355 214 [(-44319,10600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45569Form25.verified
end Cofactor45569
