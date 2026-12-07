import LinearChartForms
import Form25033x93
namespace Cofactor25033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1701750557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25033^2) : False := by
  apply PowerfulCofactorCharts.exclude 25033 1701750557 159 [(-7735,23808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25033Form93.verified
end Cofactor25033
