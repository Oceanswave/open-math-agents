import LinearChartForms
import Form35201x65
namespace Cofactor35201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1355817286) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35201^2) : False := by
  apply PowerfulCofactorCharts.exclude 35201 1355817286 188 [(-26751,22880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35201Form65.verified
end Cofactor35201
