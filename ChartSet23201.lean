import LinearChartForms
import Form23201x20
namespace Cofactor23201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1790193730) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23201^2) : False := by
  apply PowerfulCofactorCharts.exclude 23201 1790193730 153 [(-22401,6040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23201Form20.verified
end Cofactor23201
