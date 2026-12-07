import LinearChartForms
import Form35257x124
namespace Cofactor35257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1354381243) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35257^2) : False := by
  apply PowerfulCofactorCharts.exclude 35257 1354381243 188 [(-4505,34968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35257Form124.verified
end Cofactor35257
