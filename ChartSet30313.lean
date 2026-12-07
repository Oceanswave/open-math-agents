import LinearChartForms
import Form30313x27
namespace Cofactor30313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1497908280) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30313^2) : False := by
  apply PowerfulCofactorCharts.exclude 30313 1497908280 175 [(-28855,9288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30313Form27.verified
end Cofactor30313
