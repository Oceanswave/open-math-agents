import LinearChartForms
import Form35081x35
namespace Cofactor35081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1358907382) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35081^2) : False := by
  apply PowerfulCofactorCharts.exclude 35081 1358907382 188 [(-32631,12880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35081Form35.verified
end Cofactor35081
