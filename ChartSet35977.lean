import LinearChartForms
import Form35977x16
namespace Cofactor35977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1336250468) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35977^2) : False := by
  apply PowerfulCofactorCharts.exclude 35977 1336250468 190 [(-35465,6048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35977Form16.verified
end Cofactor35977
