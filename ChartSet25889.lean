import LinearChartForms
import Form25889x17
namespace Cofactor25889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1664029357) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25889^2) : False := by
  apply PowerfulCofactorCharts.exclude 25889 1664029357 161 [(-25311,5440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25889Form17.verified
end Cofactor25889
