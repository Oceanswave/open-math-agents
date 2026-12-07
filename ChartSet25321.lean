import LinearChartForms
import Form25321x36
namespace Cofactor25321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1688822211) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25321^2) : False := by
  apply PowerfulCofactorCharts.exclude 25321 1688822211 160 [(-22729,11160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25321Form36.verified
end Cofactor25321
