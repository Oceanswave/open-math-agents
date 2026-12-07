import LinearChartForms
import Form33329x52
namespace Cofactor33329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1406121921) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33329^2) : False := by
  apply PowerfulCofactorCharts.exclude 33329 1406121921 183 [(-27921,18200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33329Form52.verified
end Cofactor33329
